import JSP000299.LevProfileExtract

open Filter Topology
open scoped Classical

namespace JSP000299
open Certificates

/-- Arbitrary positive-mass true physical window, not necessarily
starting with the least positive element of the semigroup. Extract both
actual endpoints and the stabilized exact finite Lev parameters. -/
theorem exists_realized_lev_internal_window
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) {U V : ℝ}
    (hU : 0<U) (hUV : U<V) (hw : F U<F V) :
    ∃ (φ a b : ℕ→ℕ) (A B : ℝ) (g κ : ℕ),
      StrictMono φ ∧ U≤A ∧ B≤V ∧ 0<g ∧ 0<κ ∧
      (g:ℝ)*(κ:ℝ)*(F V-F U)≤B-A ∧
      Tendsto (fun i => (a i:ℝ)/r (φ i)) atTop (𝓝 A) ∧
      Tendsto (fun i => (b i:ℝ)/r (φ i)) atTop (𝓝 B) ∧
      let Q (i : ℕ) := (Finset.Icc ⌊U*r (φ i)⌋₊ ⌊V*r (φ i)⌋₊).filter (·∈S (φ i))
      Tendsto (fun i => ((Q i).card:ℝ)/r (φ i)) atTop (𝓝 (F V-F U)) ∧
      ∀ᶠ i in atTop, LevProfileSection (S (φ i)) (Q i) (a i) (b i) g κ := by
  let l (i : ℕ) := ⌊U*r i⌋₊
  let v (i : ℕ) := ⌊V*r i⌋₊
  let Q (i : ℕ) := (Finset.Icc (l i) (v i)).filter (·∈S i)
  let a (i : ℕ) := if h : (Q i).Nonempty then (Q i).min' h else 0
  let b (i : ℕ) := if h : (Q i).Nonempty then (Q i).max' h else 0
  have hv := tendsto_floor_mul_div r p.scaleTop V (hU.trans hUV).le
  have hl := tendsto_floor_mul_div r p.scaleTop U hU.le
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hln : ∀ᶠ i in atTop, 0<l i := by
    filter_upwards [hl.eventually (lt_mem_nhds hU)] with i hi
    by_contra! h
    change 0<(l i:ℝ)/r i at hi
    rw [Nat.eq_zero_of_le_zero h] at hi
    norm_num at hi
  have hmono : ∀ᶠ i in atTop, l i≤v i := by
    filter_upwards [hl.eventually_lt hv hUV,hpos] with i hi hs
    exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi).le
  have hQ := tendsto_semigroup_closedWindow_of_prefixLimit p l v hln hmono hl hv
  have hinv : Tendsto (fun i => 1/r i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hcard3 : ∀ᶠ i in atTop, 3≤(Q i).card := by
    have H := (hinv.const_mul (3:ℝ)).eventually_lt hQ (by linarith)
    filter_upwards [H,hpos] with i hi hs
    have hi' : (3:ℝ)/r i < ((Q i).card:ℝ)/r i := by
      simpa only [mul_one_div] using hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi').le
  have hsource : ∀ᶠ i in atTop,
      Q i⊆Finset.Icc (a i) (b i) ∧ a i∈Q i ∧ b i∈Q i ∧ a i<b i ∧ 3≤(Q i).card := by
    filter_upwards [hcard3] with i hic
    have hne : (Q i).Nonempty := Finset.card_pos.mp (by omega)
    have hA : a i=(Q i).min' hne := dif_pos hne
    have hB : b i=(Q i).max' hne := dif_pos hne
    have ham : a i∈Q i := by rw [hA]; exact Finset.min'_mem _ _
    have hbm : b i∈Q i := by rw [hB]; exact Finset.max'_mem _ _
    have hbd : Q i⊆Finset.Icc (a i) (b i) := by
      intro x hx
      rw [hA,hB]
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
    have hab : a i<b i := by
      by_contra! hr
      have H := Finset.card_le_card hbd
      rw [Nat.card_Icc] at H
      omega
    exact ⟨hbd,ham,hbm,hab,hic⟩
  have hbounded : ∀ᶠ i in atTop,
      ((a i:ℝ)/r i,(b i:ℝ)/r i)∈Set.Icc 0 V ×ˢ Set.Icc 0 V := by
    filter_upwards [hsource,hpos] with i hi hs
    have helper {x : ℕ} (hx : x∈Q i) : (x:ℝ)/r i∈Set.Icc 0 V := by
      have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      have HB : (x:ℝ)≤V*r i :=
        (by exact_mod_cast hh : (x:ℝ)≤(v i:ℝ)).trans (Nat.floor_le (mul_nonneg (hU.trans hUV).le hs.le))
      exact ⟨by positivity,(div_le_iff₀ hs).2 HB⟩
    exact ⟨helper hi.2.1,helper hi.2.2.1⟩
  have hcompact : IsCompact (Set.Icc (0:ℝ) V ×ˢ Set.Icc (0:ℝ) V) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨AB,hAB,χ,hχ,hABlim⟩ := hcompact.tendsto_subseq' hbounded.frequently
  let A := AB.1
  let B := AB.2
  have hAlim : Tendsto (fun i => (a (χ i):ℝ)/r (χ i)) atTop (𝓝 A) :=
    (show Tendsto Prod.fst (𝓝 AB) (𝓝 AB.1) from continuous_fst.continuousAt).comp hABlim
  have hBlim : Tendsto (fun i => (b (χ i):ℝ)/r (χ i)) atTop (𝓝 B) :=
    (show Tendsto Prod.snd (𝓝 AB) (𝓝 AB.2) from continuous_snd.continuousAt).comp hABlim
  have Hχ := hχ.tendsto_atTop
  have hA : U≤A := by
    apply le_of_tendsto_of_tendsto (hl.comp Hχ) hAlim
    filter_upwards [Hχ.eventually hsource,Hχ.eventually hpos] with i hi hs
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hi.2.1).1).1) hs.le
  obtain ⟨ψ,g,κ,hψ,hg,hκ,htypes⟩ := exists_const_lev_parameters_subsequence
    (Q ∘ χ) (a ∘ χ) (b ∘ χ) (r ∘ χ) (p.scaleTop.comp Hχ) (sub_pos.mpr hw)
    hBlim (hQ.comp Hχ) (Hχ.eventually hsource)
  let φ := χ ∘ ψ
  have hφ := hχ.comp hψ
  have Hφ := hφ.tendsto_atTop
  have hA' := hAlim.comp hψ.tendsto_atTop
  have hB' := hBlim.comp hψ.tendsto_atTop
  have hspan : (g:ℝ)*(κ:ℝ)*(F V-F U)≤B-A := by
    have H := ((hQ.comp Hφ).sub ((hinv.comp Hφ).const_mul (2:ℝ))).const_mul ((g:ℝ)*(κ:ℝ))
    simp only [mul_zero,sub_zero] at H
    apply le_of_tendsto_of_tendsto H (hB'.sub hA')
    filter_upwards [Hφ.eventually hsource,Hφ.eventually hpos] with i hi hs
    obtain ⟨_,_,HB⟩ := lev_step_kappa_product_le (Q (φ i)) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
    have ht := htypes i
    change levStep (Q (φ i)) (a (φ i))=g ∧ levKappa (Q (φ i)) (a (φ i)) (b (φ i))=κ at ht
    rw [ht.1,ht.2] at HB
    have HC : ((g:ℝ)*(κ:ℝ))*(((Q (φ i)).card:ℝ)-2)≤(b (φ i):ℝ)-(a (φ i):ℝ) := by
      have hc : 2≤(Q (φ i)).card := (by decide : 2≤3).trans hi.2.2.2.2
      have hc' : a (φ i)≤b (φ i) := hi.2.2.2.1.le
      have HZ : ((g:ℝ)*(κ:ℝ))*(((Q (φ i)).card-2:ℕ):ℝ)≤((b (φ i)-a (φ i):ℕ):ℝ) := by exact_mod_cast HB
      simpa only [Nat.cast_sub hc,Nat.cast_sub hc',Nat.cast_ofNat] using HZ
    have HH := div_le_div_of_nonneg_right HC hs.le
    simpa only [Function.comp_apply,sub_div,mul_div_assoc,mul_one_div,Q,φ] using HH
  refine ⟨φ,a ∘ φ,b ∘ φ,A,B,g,κ,hφ,hA,hAB.2.2,hg,hκ,hspan,hA',hB',hQ.comp Hφ,?_⟩
  filter_upwards [Hφ.eventually hsource] with i hi
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,fun _ hx => (Finset.mem_filter.mp hx).2,
    hi.2.2.2.2,(htypes i).1,(htypes i).2⟩

end JSP000299
