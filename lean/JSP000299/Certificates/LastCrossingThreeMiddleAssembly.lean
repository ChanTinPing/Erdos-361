import JSP000299.Certificates.LastCrossingThreeMiddleTopology
import JSP000299.Certificates.LastCrossingThreeMiddleLowStep
import JSP000299.Certificates.CentralPlateau

open Filter Topology
open scoped Classical
namespace JSP000299.Certificates
open LastCrossingThreeBoxes

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The entire middle band reduces to one rectangle. All actual selected
moduli and translated gaps are tracked on the SAME subsequence that
realizes the earliest prefix maximum. -/
theorem lastCrossing_three_middle_of_cover
    (hCover : Covered ⟨84,93,104,134,159⟩)
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hdiv : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hA0 : 10/9≤A) (hA1 : A≤4/3) :
    F C₀≤1 := by
  by_contra! hbad
  let W := C₀-2*A
  let w := F W
  have ha0 : 0<A := by linarith only [hA0]
  have hma0 := ha.mono (fun _ H => H.2.1)
  have hT := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a ha0 hn hdiv hma0 hN hA
  have hw' : 4/3-A<w := lastCrossingThree_earlyMass F A hT hz hA0 hA1 hbad
  have hw0 : 0<w := by linarith only [hw',hA1]
  have hFA := hz A le_rfl
  obtain ⟨hm,hpos,hlip⟩ := realized_standard_prefix_bounds p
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
  have hN' : Tendsto (fun i => (n' i:ℝ)/r' i) atTop (𝓝 N₀) := hN.comp hφ'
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
      TrueAperyModulus F N₀ U :=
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
  have hTB : TrueAperyModulus F N₀ B := makeModulus b hb0 hmb hB'
  have hTBs : ∀ x∈[A,B,2*A,A+B,2*B,3*A], TrueAperyModulus F N₀ x := by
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
  let D := lastCrossingGap A
  have hDE : D=(N₀-3*A)/2 := rfl
  have hD0 : 0<D := by linarith only [hDE,hA1]
  have hG1 (y : ℝ) (hy : D≤y) (hy' : y≤3) : ¬SelectedLimit S' r' y :=
    lastCrossingGap_excluded p' n' A y hNO hdv hN' hz hbad (hD0.trans_le hy) hy hy'
  have hG2 (y : ℝ) (hy : 3/2≤y) (hy' : y≤8/5) : ¬SelectedLimit S' r' y :=
    lastCrossingThree_smallGap p' n' A y hNO hdv hN' hz hA0 hbad hy hy'
  have hSel := SelectedLimit_of_tendsto b hmb hB'
  have hSelAB := SelectedLimit_of_tendsto (fun i => a' i+b i) hab habt
  have hAB : A+B<D := by
    by_contra! h
    exact hG1 _ h (by change B≤C₀-2*A at hBV; linarith only [hBV,hA0]) hSelAB
  have hBmin : 8/5<B := by
    by_contra! hBmin
    have hbHalf : B<3/2 := by
      by_contra! h
      exact hG2 _ h hBmin hSel
    have hBhalf : B<D/2 := by
      by_contra! h
      exact hG1 _ (by linarith only [h]) (by linarith only [hbHalf]) hSel.twice
    have hAD : A≤D/2 := by linarith only [hBhalf,hWs,hw0]
    have hh := repeated_fixedWindow_endpoint_bound p' n' 7 (by decide) ha0 hAD hNO hN'
    rw [hFA,sub_zero] at hh
    have hmax : max (N₀-7*A) (7*(D/2)-N₀)≤7*(4/3-A) := by
      apply max_le <;> linarith only [hDE,hA1]
    have hearly := hm hBhalf.le
    rw [← hplateau] at hearly
    change w≤F (D/2) at hearly
    have hcut : (7:ℝ)*F (D/2)≤7*(4/3-A) := by
      norm_num at hh
      rcases hh with h|h
      · exact h.trans ((le_max_left _ _).trans hmax)
      · exact h.trans ((le_max_right _ _).trans hmax)
    linarith only [hcut,hw',hearly]
  have hAMax : A≤92/75 := by linarith only [hAB,hBmin,hDE]
  have hBMax : B≤17/9 := by linarith only [hAB,hDE,hA0]
  have hBox : (⟨84,93,104,134,159⟩ : Rect).contains A B := by
    norm_num [Rect.contains,Rect.a0,Rect.a1,Rect.b0,Rect.b1,Rect.q]
    exact ⟨by linarith only [hA0],by linarith only [hAMax],
      by linarith only [hBmin],by linarith only [hBMax]⟩
  refine not_lt_of_ge (hCover hBox
    ⟨hm,hlip,hpos,hz,hA0,hAMax,hBmin.le,by linarith only [hAB],hBV,hw',hWs,hplateau,
     hTBs,?_,?_⟩) hbad
  · intro _ hAA hBB
    exact (lastCrossingThree_smallStepImpossible a' b n' g κ p'.scaleTop hA' hB' hN' hmass hactual
      hNO hdv hg hκ hspan hw' hAA hBmin.le hBB).elim
  · intro gap u v k L R hL hLR hLo hHi
    cases gap
    · exact lastCrossingThree_affine_flat p' a' b hma hmb hA' hB' hG1 u v k hL hLR hLo hHi
    · exact lastCrossingThree_affine_flat p' a' b hma hmb hA' hB' hG2 u v k hL hLR hLo hHi

end JSP000299.Certificates
