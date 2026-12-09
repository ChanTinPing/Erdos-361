import JSP000299.FourthCrossingFiveRows
import JSP000299.LevActualShiftObstruction
import JSP000299.LevSelectedShift
import JSP000299.ShiftedFixedEndpointLimit

open Filter Topology
open scoped Classical
namespace JSP000299.FourthCrossing
open Certificates

/-- A dense low window of the true five-layer profile forbids a real
selected high point. The margin is in the actual eleven-fold Lev band. -/
theorem five_high_excluded
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hA0 : 13/15≤A) (hw : 7/200<F ((capR-A)/4)) :
    ∀ b, 132/125≤b → b≤capR-4*A → ¬SelectedLimit S r b := by
  intro x hx0 hx1
  let G := (capR-A)/4
  let w := F G
  have hGR : G=(capR-A)/4 := rfl
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  have hw' : 7/200<w := hw
  have hA' : 0<A := by linarith only [hA0]
  have hzero := realized_prefix_vanish_to_least p a (ha.mono (fun _ H v hv hpos => H.2.2 v hv hpos)) hA
  have hz := hzero A le_rfl
  have hG : A<G := by
    by_contra! H
    have hg := hzero G H
    change 7/200<F G at hw'
    linarith only [hg,hw']
  have hF : F A<F G := by rw [hz]; exact (by linarith only [hw'] : 0<w)
  rintro ⟨χ,xs,hχ,hxs,hxl⟩
  let S₁ := S ∘ χ
  let r₁ := r ∘ χ
  let n₁ := n ∘ χ
  let a₁ := a ∘ χ
  have hχ' := hχ.tendsto_atTop
  have p₁ := RealizedPrefixLimit_on_subsequence p hχ
  have ha₁ : ∀ᶠ i in atTop, 0<a₁ i ∧ a₁ i∈S₁ i ∧ ∀ v∈S₁ i, 0<v→a₁ i≤v := hχ'.eventually ha
  have hA₁ : Tendsto (fun i => (a₁ i:ℝ)/r₁ i) atTop (𝓝 A) := hA.comp hχ'
  have hN₁ : Tendsto (fun i => (n₁ i:ℝ)/r₁ i) atTop (𝓝 targetR) := hN.comp hχ'
  have hn₁ : ∀ᶠ i in atTop, n₁ i∉S₁ i := hχ'.eventually hn
  obtain ⟨φ,b,B,g,k,hφ,hB,hg,hk,hspan,hBlim,hsrc⟩ :=
    exists_realized_lev_profile_section p₁ a₁ ha₁ hA₁ hA' hG hF
  let S₂ := S₁ ∘ φ
  let r₂ := r₁ ∘ φ
  let n₂ := n₁ ∘ φ
  let a₂ := a₁ ∘ φ
  let x₂ := xs ∘ φ
  let v (i : ℕ) := ⌊G*r₂ i⌋₊
  let P (i : ℕ) := (Finset.Icc (a₂ i) (v i)).filter (·∈S₂ i)
  have hφ' := hφ.tendsto_atTop
  have p₂ := RealizedPrefixLimit_on_subsequence p₁ hφ
  have hA₂ : Tendsto (fun i => (a₂ i:ℝ)/r₂ i) atTop (𝓝 A) := hA₁.comp hφ'
  have hN₂ : Tendsto (fun i => (n₂ i:ℝ)/r₂ i) atTop (𝓝 targetR) := hN₁.comp hφ'
  have hX₂ : Tendsto (fun i => (x₂ i:ℝ)/r₂ i) atTop (𝓝 x) := hxl.comp hφ'
  have hn₂ : ∀ᶠ i in atTop, n₂ i∉S₂ i := hφ'.eventually hn₁
  have hx₂ : ∀ᶠ i in atTop, x₂ i∈S₂ i := hφ'.eventually hxs
  change (g:ℝ)*(k:ℝ)*(F G-F A)≤B-A at hspan
  rw [hz,sub_zero] at hspan
  change (g:ℝ)*(k:ℝ)*w≤B-A at hspan
  have hProd : g*k<2 := by
    by_contra! H
    have H' : (2:ℝ)≤(g:ℝ)*(k:ℝ) := by exact_mod_cast H
    have HH := mul_le_mul_of_nonneg_right H' (show 0≤w by linarith only [hw'])
    linarith only [HH,hspan,hB,hGR,hc,hA0,hw']
  have h1 := Nat.le_mul_of_pos_right g hk
  have h2 := Nat.le_mul_of_pos_left k hg
  have hg1 : g=1 := by omega
  have hk1 : k=1 := by omega
  subst g k
  norm_num at hspan
  have hv := tendsto_floor_mul_div r₂ p₂.scaleTop G (hA'.le.trans hG.le)
  have hapos : ∀ᶠ i in atTop, 0<a₂ i := hφ'.eventually (ha₁.mono (fun _ H => H.1))
  have hav : ∀ᶠ i in atTop, a₂ i≤v i := by
    filter_upwards [hA₂.eventually_lt hv hG,p₂.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i hi hp
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r₂ i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₂ a₂ v hapos hav hA₂ hv
    rw [hz,sub_zero] at H
    exact H
  have H := lev_actual_shift_obstruction (S:=S₂) (P:=P) a₂ b n₂ x₂ 11 2 1 1
    (by decide) p₂.scaleTop hA₂ hBlim hN₂ hX₂ hmass hsrc hn₂ hx₂
    (Eventually.of_forall (fun _ => by norm_num)) (by norm_num; linarith only [hx1,hc,hA0,hnR])
  norm_num at H
  rcases H with H|H
  · have hA9 : A<9/10 := by linarith only [hx0,hx1,hc]
    linarith only [H,hB,hGR,hc,hnR,hA9,hw',hx1]
  · linarith only [H,hspan,hA0,hx0,hw',hnR]

theorem fiveLayers_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hA0 : capR≤6*A) (hA1 : 5*A≤capR) :
    F capR≤1 := by
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  by_cases ha0 : A≤13/15
  · exact five_initial_score F A hT hA0 ha0 hz
  have ha0' : 13/15≤A := (lt_of_not_ge ha0).le
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hScore := five_partial_score F A hT hm hu ha0' hA1
  let G := (capR-A)/4
  let V := capR-4*A
  have hGr : G=(capR-A)/4 := rfl
  have hVr : V=capR-4*A := rfl
  have hG0 : 23/25≤G := by linarith only [hGr,hc,hA1]
  have hGV : G≤V := by linarith only [hGr,hVr,hA1]
  have hG132 : G≤132/125 := by linarith only [hGr,hc,ha0']
  have hFGA : F G≤G-A := by
    have H := hu A G (by linarith only [hGr,hA1])
    rw [hz A le_rfl,sub_zero] at H
    exact H
  by_contra! hbad
  have no_b (b : ℝ) (hGb : G≤b)
      (hb : (23/25≤b ∧ b≤132/125) ∨ (16/15≤b ∧ b≤59/54)) :
      ¬SelectedLimit S r b := by
    have hB : 0<b := by linarith only [hG0,hGb]
    apply no_selected_of_modulus_score p n hn hdiv hN hbad hB
    intro ht
    exact low_four_score F b ht hm hu (hG0.trans hGb) (hb.imp And.right id) (hz _ (by linarith only [hGr,hGb]))
  have hsame (z : ℝ) (h1 : G≤z) (h2 : z≤132/125) : F z=F G := by
    apply profile_constant_of_no_selected_open p (by linarith only [hG0]) h1
    intro b hGb hbz
    exact no_b b hGb.le (.inl ⟨hG0.trans hGb.le,hbz.le.trans h2⟩)
  have hlow (hEq : F V=F G) : False := by
    change F capR≤_+_+F V at hScore
    rw [hEq] at hScore
    by_cases H : 9/10≤A
    · rw [max_eq_left (by linarith only [H])] at hScore
      linarith only [hScore,hFGA,hGr,hc,H,hbad]
    · have H' := (lt_of_not_ge H).le
      rw [max_eq_right (by linarith only [H'])] at hScore
      linarith only [hScore,hFGA,hGr,hc,ha0',hbad]
  by_cases hV0 : V≤132/125
  · exact hlow (hsame V hGV hV0)
  have hV0' := lt_of_not_ge hV0
  have hA9 : A≤9/10 := by linarith only [hV0',hVr,hc]
  rw [max_eq_right (by linarith only [hA9])] at hScore
  have hp : 1/10-A/26<F V := by
    change F capR≤_+_+F V at hScore
    linarith only [hScore,hbad]
  have hF1 := hsame (132/125) hG132 le_rfl
  have hF2 : F (59/54)=F (16/15) := by
    apply profile_constant_of_no_selected_open p (by norm_num) (by norm_num)
    intro b hb hb'
    exact no_b b (by linarith only [hG132,hb]) (.inr ⟨hb.le,hb'.le⟩)
  have H1 := hu (132/125) (16/15) (by norm_num)
  have hvbound : F V≤F G+(16/15-132/125)+((12-A)/10-59/54) := by
    by_cases H : V≤59/54
    · have HM := hm H
      rw [hF2] at HM
      linarith only [HM,H1,hF1,hA9]
    · have H' := (lt_of_not_ge H).le
      have HB := repeated_shifted_fixedWindow_endpoint_bound p n a 10 (by decide)
        (U:=59/54) (V:=V) (by norm_num) H' hn (ha.mono (fun _ H => H.2.1)) hN hA
      change 10*(F V-F (59/54))≤ max (targetR-A-10*(59/54)) (10*V-(targetR-A)) at HB
      rw [max_eq_left (by linarith only [hVr,hc,hnR,ha0'])] at HB
      rw [hF2] at HB
      linarith only [HB,H1,hF1,hnR]
  have hw : 7/200<F G := by linarith only [hp,hvbound,ha0']
  apply hlow
  apply profile_constant_of_no_selected_open p (by linarith only [hG0]) hGV
  intro b hb hb'
  by_cases H : b≤132/125
  · exact no_b b hb.le (.inl ⟨hG0.trans hb.le,H⟩)
  · exact five_high_excluded p n a A hn ha hN hA ha0' hw b (lt_of_not_ge H).le hb'.le

end JSP000299.FourthCrossing
