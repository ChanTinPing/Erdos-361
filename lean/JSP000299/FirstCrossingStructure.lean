import JSP000299.FirstCrossingRankOne
import JSP000299.SmallMultiplicity

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

/-- The genuine residual interface for the sole hard odd rank-two case,
after extracting the canonical finite Lev section from the profile. -/
def FirstCrossingOddResidual : Prop :=
  ∀ {S : ℕ→AddSubmonoid ℕ} {P : ℕ→Finset ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ},
    RealizedPrefixLimit S scale F → ∀ (a b n : ℕ→ℕ) {A B w : ℝ},
    FirstCrossHard A B w →
    Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A) →
    Tendsto (fun i => (b i:ℝ)/scale i) atTop (𝓝 B) →
    Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 (20:ℝ)) →
    Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w) →
    (∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 2 1) →
    (∀ᶠ i in atTop, n i∉S i) →
    (∀ᶠ i in atTop, 2∣n i) →
    (∀ᶠ i in atTop, ¬2∣a i) →
    w=F (firstCrossC-A) →
    2*w≤B-A → F firstCrossC≤1

theorem firstCrossing_hardTwoLayers_from_odd
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hn : ∀ᶠ i in atTop, n i∉S i) (hnEven : ∀ᶠ i in atTop, 2∣n i)
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 (20:ℝ)))
    (hA₀ : 7/3≤A) (hA₁ : A≤18/7)
    (hw : (3-A)/2<F (firstCrossC-A)) (hOdd : FirstCrossingOddResidual) :
    F firstCrossC≤1 := by
  let C := firstCrossC
  have hc : C=79/14 := rfl
  have hA0 : 0<A := by linarith
  have hAV : A<C-A := by linarith
  have hzero := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  let w := F (C-A)
  have hFA := hzero A le_rfl
  have hw0 : 0<w := by dsimp only [w]; linarith
  have hF : F A<F (C-A) := by rw [hFA]; exact hw0
  obtain ⟨φ,b,B,g,κ,hφ,hBD,hg,hκ,hspan,hB,hs⟩ :=
    exists_realized_lev_profile_section p a ha hA hA0 hAV hF
  have hφ' := hφ.tendsto_atTop
  let S' := S ∘ φ
  let r := scale ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let V := C-A
  let v (i : ℕ) := ⌊V*r i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  change (g:ℝ)*(κ:ℝ)*(F V-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤B-A at hspan
  have hh : FirstCrossHard A B w := ⟨hA₀,hA₁,hBD,hw⟩
  have hType := hh.type_pair hg hκ hspan
  have p' : RealizedPrefixLimit S' r F := RealizedPrefixLimit_on_subsequence p hφ
  have hN' : Tendsto (fun i => (n' i:ℝ)/r i) atTop (𝓝 (20:ℝ)) := hN.comp hφ'
  have hA' : Tendsto (fun i => (a' i:ℝ)/r i) atTop (𝓝 A) := hA.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  have hNE : ∀ᶠ i in atTop, 2∣n' i := hφ'.eventually hnEven
  have hV : Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 V) :=
    tendsto_floor_mul_div r p'.scaleTop V (by dsimp only [V]; linarith)
  have hact : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hV hAV,p'.scaleTop.eventually
      (eventually_gt_atTop (0:ℝ))] with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hact hav hA' hV
    rw [hFA,sub_zero] at H
    exact H
  change ∀ᶠ i in atTop, LevProfileSection (S' i) (P i) (a' i) (b i) g κ at hs
  have hB' : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B) := hB
  rcases hType with ⟨hG,hK⟩|⟨hG,hK⟩
  · subst g
    have hspan' : (κ:ℝ)*w≤B-A := by norm_num at hspan; exact hspan
    exact firstCrossing_rankOne_finish p' a' b n' κ hh hA' hB' hN' hmass hs hNO rfl hFA hspan' hK
  · subst g κ
    have hspan' : 2*w≤B-A := by norm_num at hspan; exact hspan
    have hg := hh.g2_even_seven hspan'
    have hZero : Tendsto (fun i : ℕ => ((0:ℕ):ℝ)/r i) atTop (𝓝 (0:ℝ)) := by
      simp only [Nat.cast_zero,zero_div]
      exact tendsto_const_nhds
    have hOuter := lev_eventually_no_selected_residue_window (S:=S') (P:=P) (scale:=r)
      a' b n' (fun _ => 0) (fun _ => 0) 7 0 2 1 (by decide) p'.scaleTop
      hA' hB' hZero hZero hN' hmass hs hNO (by norm_num)
      (by norm_num; linarith only [hg.1]) (by norm_num; linarith only [hg.2])
    have hAO : ∀ᶠ i in atTop, ¬2∣a' i := by
      filter_upwards [hOuter,hNE] with i hi hni
      intro h
      have hCong : ((2:ℕ):ℤ) ∣ (n' i:ℤ)-((0:ℕ):ℤ)*((0:ℕ):ℤ)-((7:ℕ):ℤ)*a' i := by
        norm_num; omega
      exact hi 0 le_rfl le_rfl (S' i).zero_mem hCong
    exact hOdd p' a' b n' hh hA' hB' hN' hmass hs hNO hNE hAO rfl hspan'

/-- All profile regimes at 79/280 other than its narrow, genuine
two-layer odd rank-two geometry. -/
theorem firstCrossing_realized_upper_from_odd
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 (20:ℝ)))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hOdd : FirstCrossingOddResidual) : F firstCrossC≤1 := by
  let C := firstCrossC
  have hc : C=79/14 := rfl
  have hA0 : 0≤A := ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop
    (0:ℝ))).mono (fun _ hi => by positivity))
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  by_cases hAZ : A=0
  · rw [hAZ] at hA
    have H := shrinking_multiplicity_profile_bound p n a 7 (by decide) (C:=C)
      (by norm_num [hc]) (by norm_num [hc]) hA hN hn hd ha
    exact H.trans (by norm_num [hc])
  have hApos := lt_of_le_of_ne hA0 (Ne.symm hAZ)
  by_cases hbig : C≤A
  · rw [hz C hbig]; norm_num
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd
    (ha.mono (fun _ H => H.2.1)) hN hA
  by_cases hhalf : C≤2*A
  · by_cases h4 : A≤4
    · have H := adjustable_singleLayer_bound F 20 C A A 4 (by decide) (by norm_num) (by norm_num [hc])
        ht hz hu (Or.inl (by linarith))
      apply H.trans
      apply max_le <;> norm_num [hc] <;> linarith
    · have H := repeated_fixedWindow_endpoint_bound p n 4 (by decide) (U:=A) (V:=C)
        hApos (le_of_lt (lt_of_not_ge hbig)) hn hN
      rw [hz A le_rfl,sub_zero] at H
      change 4*F C≤max (20-4*A) (4*C-20) at H
      have hK : max (20-4*A) (4*C-20)≤4 := max_le (by linarith) (by norm_num [hc])
      linarith only [H.trans hK]
  let L := ⌊C/A⌋₊
  have hL : 2≤L := Nat.le_floor ((le_div_iff₀ hApos).mpr (by push_cast; exact (lt_of_not_ge hhalf).le))
  have hlo : (L:ℝ)*A≤C := (le_div_iff₀ hApos).mp (Nat.floor_le (div_nonneg (by norm_num [hc]) hA0))
  have hhi : C≤((L:ℝ)+1)*A := ((div_lt_iff₀ hApos).mp (Nat.lt_floor_add_one (C/A))).le
  by_cases hL3 : 3≤L
  · exact firstCrossing_manyLayers F A L hL3 ht hz hu hlo hhi
  have hL2 : L=2 := by omega
  rw [hL2] at hlo hhi
  norm_num at hlo hhi
  have hrows := firstCrossing_twoLayer_rows F A ht hz hlo hhi
  by_cases hLow : A≤7/3
  · exact hrows.1 hLow
  by_cases hHigh : 18/7≤A
  · have H := repeated_fixedWindow_endpoint_bound p n 7 (by decide) (U:=A) (V:=C-A)
      hApos (by linarith) hn hN
    rw [hz A le_rfl,sub_zero] at H
    change 7*F (C-A)≤max (20-7*A) (7*(C-A)-20) at H
    rw [max_eq_left (by linarith only [hc] : 7*(C-A)-20≤20-7*A)] at H
    change F C≤1
    have HH := hrows.2.2 hHigh
    change F C≤A/4+F (C-A) at HH
    linarith only [H,HH,hHigh]
  by_contra! hbad
  have HH := hrows.2.1 (by linarith)
  have Hmass : (3-A)/2<F (C-A) := by
    change F C≤A/3+2*F (C-A)/3 at HH
    change 1<F C at hbad
    linarith only [HH,hbad]
  exact not_lt_of_ge (firstCrossing_hardTwoLayers_from_odd p n a hn (hd 2 (by decide)) hA ha hN
    (by linarith) (by linarith) Hmass hOdd) hbad

end JSP000299
