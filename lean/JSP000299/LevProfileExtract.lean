import JSP000299.LevParameterExtract
import JSP000299.Certificates.CentralSelectedLimits

open Filter Topology
open scoped Classical

namespace JSP000299
open Certificates

/-- Qualitative finite input for a Lev section with no designated target
or offset. These can be imposed later, on the same selected subsequence. -/
structure LevProfileSection (S : AddSubmonoid ℕ) (P : Finset ℕ) (a b g κ : ℕ) : Prop where
  bounds : P ⊆ Finset.Icc a b
  min_mem : a ∈ P
  max_mem : b ∈ P
  increasing : a < b
  included : ∀ x∈P, x∈S
  three : 3≤P.card
  step : levStep P a=g
  antiDensity : levKappa P a b=κ

/-- Any true positive-mass window above an actual least selected position
has a subsequence with bounded endpoint and constant canonical Lev types.
The exact limiting product constraint remains on actual mass. -/
theorem exists_realized_lev_profile_section
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (a : ℕ→ℕ) {A V : ℝ}
    (hactual : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hA0 : 0<A) (hAV : A<V) (hw : F A<F V) :
    ∃ (φ b : ℕ→ℕ) (B : ℝ) (g κ : ℕ),
      StrictMono φ ∧ B≤V ∧ 0<g ∧ 0<κ ∧
      (g:ℝ)*(κ:ℝ)*(F V-F A)≤B-A ∧
      Tendsto (fun i => (b i:ℝ)/scale (φ i)) atTop (𝓝 B) ∧
      let P (i : ℕ) := (Finset.Icc (a (φ i)) ⌊V*scale (φ i)⌋₊).filter (·∈S (φ i))
      ∀ᶠ i in atTop, LevProfileSection (S (φ i)) (P i) (a (φ i)) (b i) g κ := by
  classical
  let v (i : ℕ) := ⌊V*scale i⌋₊
  let P (i : ℕ) := (Finset.Icc (a i) (v i)).filter (·∈S i)
  let b (i : ℕ) := if h : (P i).Nonempty then (P i).max' h else 0
  have V0 := hA0.trans hAV
  have hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 V) :=
    tendsto_floor_mul_div scale p.scaleTop V V0.le
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hav : ∀ᶠ i in atTop, a i≤v i := by
    filter_upwards [hA.eventually_lt hV hAV,hpos] with i hi hs
    exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi).le
  have hP := tendsto_semigroup_closedWindow_of_prefixLimit p a v
    (hactual.mono (fun _ h => h.1)) hav hA hV
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hcard3 : ∀ᶠ i in atTop, 3≤(P i).card := by
    have H := (hinv.const_mul (3:ℝ)).eventually_lt hP (by linarith)
    filter_upwards [H,hpos] with i hi hs
    have hi' : (3:ℝ)/scale i < ((P i).card:ℝ)/scale i := by
      simpa only [mul_one_div] using hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi').le
  have hsource : ∀ᶠ i in atTop,
      P i⊆Finset.Icc (a i) (b i) ∧ a i∈P i ∧ b i∈P i ∧ a i < b i ∧ 3≤(P i).card := by
    filter_upwards [hactual,hav,hcard3] with i hi hiv hic
    have hne : (P i).Nonempty := Finset.card_pos.mp (by omega)
    have hb : b i = (P i).max' hne := dif_pos hne
    have hbm : b i∈P i := by rw [hb]; exact Finset.max'_mem _ _
    have ham : a i∈P i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hiv⟩,hi.2.1⟩
    have hbd : P i⊆Finset.Icc (a i) (b i) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1,
        by rw [hb]; exact Finset.le_max' _ _ hx⟩
    have hab : a i < b i := by
      by_contra! hr
      have H := Finset.card_le_card hbd
      rw [Nat.card_Icc] at H
      omega
    exact ⟨hbd,ham,hbm,hab,hic⟩
  have hBbounded : ∀ᶠ i in atTop, (b i:ℝ)/scale i ∈ Set.Icc 0 V := by
    filter_upwards [hsource,hpos] with i hi hs
    have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi.2.2.1).1).2
    have HB : (b i:ℝ)≤V*scale i :=
      (by exact_mod_cast hh : (b i:ℝ)≤(v i:ℝ)).trans (Nat.floor_le (mul_nonneg V0.le hs.le))
    exact ⟨by positivity,(div_le_iff₀ hs).2 HB⟩
  obtain ⟨B,hB,χ,hχ,hBlim⟩ := isCompact_Icc.tendsto_subseq' hBbounded.frequently
  have Hχ := hχ.tendsto_atTop
  obtain ⟨ψ,g,κ,hψ,hg,hκ,htypes⟩ := exists_const_lev_parameters_subsequence
    (P ∘ χ) (a ∘ χ) (b ∘ χ) (scale ∘ χ) (p.scaleTop.comp Hχ) (sub_pos.mpr hw)
    hBlim (hP.comp Hχ) (Hχ.eventually hsource)
  let φ := χ ∘ ψ
  have hφ := hχ.comp hψ
  have Hφ := hφ.tendsto_atTop
  have hspan : (g:ℝ)*(κ:ℝ)*(F V-F A)≤B-A := by
    have H := ((hP.comp Hφ).sub ((hinv.comp Hφ).const_mul (2:ℝ))).const_mul ((g:ℝ)*(κ:ℝ))
    simp only [mul_zero,sub_zero] at H
    apply le_of_tendsto_of_tendsto H ((hBlim.comp hψ.tendsto_atTop).sub (hA.comp Hφ))
    filter_upwards [Hφ.eventually hsource,Hφ.eventually hpos] with i hi hs
    obtain ⟨_,_,HB⟩ := lev_step_kappa_product_le (P (φ i)) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    have ht := htypes i
    change levStep (P (φ i)) (a (φ i))=g ∧ levKappa (P (φ i)) (a (φ i)) (b (φ i))=κ at ht
    rw [ht.1,ht.2] at HB
    have HC : ((g:ℝ)*(κ:ℝ))*(((P (φ i)).card:ℝ)-2)≤(b (φ i):ℝ)-(a (φ i):ℝ) := by
      have hc : 2≤(P (φ i)).card := (by decide : 2≤3).trans hi.2.2.2.2
      have hc' : a (φ i)≤b (φ i) := hi.2.2.2.1.le
      have HZ : ((g:ℝ)*(κ:ℝ))*(((P (φ i)).card-2:ℕ):ℝ)≤((b (φ i)-a (φ i):ℕ):ℝ) := by exact_mod_cast HB
      simpa only [Nat.cast_sub hc,Nat.cast_sub hc',Nat.cast_ofNat] using HZ
    have HH := div_le_div_of_nonneg_right HC hs.le
    simpa only [Function.comp_apply,sub_div,mul_div_assoc,mul_one_div,P,φ] using HH
  refine ⟨φ,b ∘ φ,B,g,κ,hφ,hB.2,hg,hκ,hspan,hBlim.comp hψ.tendsto_atTop,?_⟩
  filter_upwards [Hφ.eventually hsource] with i hi
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,fun _ hx => (Finset.mem_filter.mp hx).2,
    hi.2.2.2.2,(htypes i).1,(htypes i).2⟩

end JSP000299
