import JSP000299.S8.ThreeLayer
import JSP000299.S8.ThreeLayerLow
import JSP000299.S8.ThreeLayerArcMass
import JSP000299.S8.ThreeLayerTopGap
import JSP000299.Certificates.CentralPlateau

open Filter Topology
open scoped Classical
namespace JSP000299.S8
open Certificates

/-- The six selected periods for the S8 certificates belong to one
realized profile; the early plateau comes from an actual maximum. -/
structure ThreeLayerBoxInputs (F : ℝ→ℝ) (A B : ℝ) : Prop where
  earlyTop : B≤capR-2*A
  earlyMass : 47/84-A/3<F (capR-2*A)
  earlySpan : F (capR-2*A)≤B-A
  plateau : F (capR-2*A)=F B
  moduli : ∀ b∈[A,B,2*A,A+B,2*B,3*A], TrueAperyModulus F targetR b

/-- Reduction of the two unreplayed box ranges to their genuine high
earliest endpoints. In particular the entire middle low-only region
is already discharged by the analytic two-end argument. -/
theorem exists_threeLayer_boxInputs
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hAcap : 3*A≤capR) (hAtail : capR≤4*A)
    (hA0 : 7/6≤A) (hA1 : A≤62/49) (hbad : 1<F capR) :
    ∃ B, ThreeLayerBoxInputs F A B ∧
      ((A≤17/14 ∧ 8/5<B) ∨ (17/14≤A ∧ A<79/63 ∧ A+8/21<B ∧ B<gapD A-A)) := by
  let W := capR-2*A
  let w := F W
  have hc : capR=59/14 := rfl
  have ha0 : 0<A := by linarith only [hA0]
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  obtain ⟨hm,_,_⟩ := realized_standard_prefix_bounds p
  have hw' : 47/84-A/3<w := three_layer_early_mass_aligned p a A (ha.mono (fun _ hi => hi.2.1))
    hA hz hT hA0 (by linarith only [hA1]) hAtail hbad
  have hw0 : 0<w := by linarith only [hw',hA1]
  have hwA : F A<F W := by rw [hFA]; exact hw0
  have hAV : A<W := by by_contra! hh; exact not_lt_of_ge (hm hh) hwA
  obtain ⟨φ,b,B,g,κ,hφ,hBV,hg,hκ,hspan,hBlim,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA ha0 hAV hwA
  let S' := S ∘ φ
  let r' := r ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let v (i : ℕ) := ⌊W*r' i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  have hφ' := hφ.tendsto_atTop
  have p' := RealizedPrefixLimit_on_subsequence p hφ
  have hA' : Tendsto (fun i => (a' i:ℝ)/r' i) atTop (𝓝 A) := hA.comp hφ'
  have hB' : Tendsto (fun i => (b i:ℝ)/r' i) atTop (𝓝 B) := hBlim
  have hN' : Tendsto (fun i => (n' i:ℝ)/r' i) atTop (𝓝 targetR) := hN.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  have hdv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n' i := fun d hh => hφ'.eventually (hdiv d hh)
  change (g:ℝ)*(κ:ℝ)*(F W-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  have hmul : (1:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast Nat.mul_pos hg hκ
  have hWs : w≤B-A := by
    have := mul_le_mul_of_nonneg_right hmul hw0.le
    linarith only [this,hspan]
  have hb0 : 0<B := by linarith only [hWs,ha0,hw0]
  have hvlim : Tendsto (fun i => (v i:ℝ)/r' i) atTop (𝓝 W) :=
    tendsto_floor_mul_div r' p'.scaleTop W (ha0.trans hAV).le
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hvlim hAV,p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i h hp
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp h).le
  have hapos : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r' i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hapos hav hA' hvlim
    rw [hFA,sub_zero] at H
    exact H
  have hactual : ∀ᶠ i in atTop, LevProfileSection (S' i) (P i) (a' i) (b i) g κ := hsrc
  have hmb : ∀ᶠ i in atTop, b i∈S' i := hactual.mono (fun _ hi => hi.included _ hi.max_mem)
  have hma : ∀ᶠ i in atTop, a' i∈S' i := hactual.mono (fun _ hi => hi.included _ hi.min_mem)
  have hmax : ∀ᶠ i in atTop, b i≤v i ∧ ∀ x : ℕ, x∈S' i → x≤v i → x≤b i := by
    filter_upwards [hactual] with i hi
    constructor
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi.max_mem).1).2
    · intro x hx hv
      by_cases h : x≤a' i
      · exact h.trans hi.increasing.le
      · exact (Finset.mem_Icc.mp (hi.bounds (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_of_not_ge h,hv⟩,hx⟩))).2
  have hplateau : F W=F B :=
    realized_prefix_plateau_of_earlyMax p' b v hB' hvlim hmax hb0.le le_rfl hBV le_rfl
  have makeModulus (u : ℕ→ℕ) {U : ℝ}
      (hU : 0<U) (hsel : ∀ᶠ i in atTop, u i∈S' i)
      (hlim : Tendsto (fun i => (u i:ℝ)/r' i) atTop (𝓝 U)) :
      TrueAperyModulus F targetR U :=
    certificate_trueAperyModulus_of_prefixLimit p' n' u hU hNO hdv hsel hN' hlim
  have hmSum {x y : ℕ→ℕ} {X Y : ℝ}
      (hx : ∀ᶠ i in atTop, x i∈S' i) (hy : ∀ᶠ i in atTop, y i∈S' i)
      (hX : Tendsto (fun i => (x i:ℝ)/r' i) atTop (𝓝 X))
      (hY : Tendsto (fun i => (y i:ℝ)/r' i) atTop (𝓝 Y)) :
      (∀ᶠ i in atTop, x i+y i∈S' i) ∧
      Tendsto (fun i => ((x i+y i:ℕ):ℝ)/r' i) atTop (𝓝 (X+Y)) := by
    refine ⟨?_,?_⟩
    · filter_upwards [hx,hy] with i hi hj
      exact (S' i).add_mem hi hj
    · simpa only [Nat.cast_add,add_div] using hX.add hY
  obtain ⟨haa,haat⟩ := hmSum hma hma hA' hA'
  obtain ⟨hab,habt⟩ := hmSum hma hmb hA' hB'
  obtain ⟨hbb,hbbt⟩ := hmSum hmb hmb hB' hB'
  obtain ⟨haaa,haaat⟩ := hmSum haa hma haat hA'
  have hTB : TrueAperyModulus F targetR B := makeModulus b hb0 hmb hB'
  have hTBs : ∀ x∈[A,B,2*A,A+B,2*B,3*A], TrueAperyModulus F targetR x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hT
    · exact hTB
    · rw [two_mul]
      exact makeModulus (fun i => a' i+a' i) (add_pos ha0 ha0) haa haat
    · exact makeModulus (fun i => a' i+b i) (add_pos ha0 hb0) hab habt
    · rw [two_mul]
      exact makeModulus (fun i => b i+b i) (add_pos hb0 hb0) hbb hbbt
    · rw [show 3*A=(A+A)+A by ring]
      exact makeModulus (fun i => (a' i+a' i)+a' i) (add_pos (add_pos ha0 ha0) ha0) haaa haaat
  refine ⟨B,⟨hBV,hw',hWs,hplateau,hTBs⟩,?_⟩
  by_cases haLo : A≤17/14
  · refine Or.inl ⟨haLo,?_⟩
    have hLarge := low_early_max_large n' a' b p'.scaleTop hNO hdv hN' hA' hB' hmass hactual
      hg hκ hspan hA0 haLo (by linarith only [hw',haLo])
    by_contra! hBcap
    have hh := low_true_twoLayer_score F B hTB
      (by linarith only [hLarge,haLo,hc]) (by linarith only [hLarge,haLo,hc]) hBcap
      (hz _ (by linarith only [hLarge]))
    exact not_lt_of_ge hh hbad
  · have hAlo : 17/14≤A := (lt_of_not_ge haLo).le
    have hBno : ¬B<3/2 := fun h =>
      threeLayer_close_of_low_early_section p' n' a' b hNO hdv hN' hA' hB' hmass hactual
        hg hκ hspan hAlo hAcap hAtail hT hz rfl h hbad
    have hSel := SelectedLimit_of_tendsto b hmb hB'
    have hSelAB := SelectedLimit_of_tendsto (fun i => a' i+b i) hab habt
    have hTop : A<79/63 := by
      by_contra! hh
      exact no_selected_high_early_from_79_63 p' n' a' A hNO hdv hma hN' hA' hT hz hAcap hh hbad B
        (le_of_not_gt hBno) hBV hSel
    have hu1 : A+8/21<B := by
      by_contra! hh
      exact no_selected_middle_early p' n' A hNO hdv hN' hT hz hAlo hA1 hbad B
        (le_of_not_gt hBno) hh hSel
    have hu2 : B<gapD A-A := by
      by_contra! hh
      exact no_selected_gapD p' n' A hNO hdv hN' hz hAcap hbad (A+B)
        (by linarith only [hh]) (by change B≤capR-2*A at hBV; linarith only [hBV,hAlo,hc]) hSelAB
    exact Or.inr ⟨hAlo,hTop,hu1,hu2⟩

end JSP000299.S8
