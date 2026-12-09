import JSP000299.FourthCrossingFourRows
import JSP000299.MinSelectedProfileGap
import JSP000299.ShiftedFixedEndpointLimit

open Filter Topology
namespace JSP000299.FourthCrossing
open Certificates

theorem four_low_gap_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (hA0 : 132/125≤A) (hA1 : A≤16/15) : F capR≤1 := by
  let G := (capR-A)/3
  let V := capR-3*A
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  have hGr : G=(capR-A)/3 := rfl
  have hVr : V=capR-3*A := rfl
  have hGlo : 59/54≤G := by linarith only [hGr,hc,hA1]
  have hGhi : G≤4/3 := by linarith only [hGr,hc,hA0]
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  by_contra! hbad
  have lo := four_first_three17 F A hT hA0 (by linarith only [hc,hA1])
  have hw : 1-17*A/20<F V := by linarith only [lo,hbad]
  have no₄ (b) (h0 : 16/15≤b) (h1 : b≤59/54) : ¬SelectedLimit S r b := by
    apply no_selected_of_modulus_score p n hn hdiv hN hbad (by linarith only [h0])
    intro ht
    exact low_four_score F b ht hm hu (by linarith only [h0]) (.inr ⟨h0,h1⟩)
      (hz _ (by linarith only [h0,hA0,hc]))
  have no₃ (b) (h0 : G≤b) (h1 : b≤4/3) : ¬SelectedLimit S r b := by
    apply no_selected_of_modulus_score p n hn hdiv hN hbad (by linarith only [h0,hGlo])
    intro ht
    exact low_three_score F b ht hm hu (by linarith only [h0,hGr,hc,hA1]) h1
      (hz _ (by linarith only [h0,hGr]))
  have hF₄ : F (59/54)=F (16/15) := by
    apply profile_constant_of_no_selected_open p (by norm_num) (by norm_num)
    intro b hb hb'
    exact no₄ b hb.le hb'.le
  have hF₃ : F (4/3)=F G := by
    apply profile_constant_of_no_selected_open p (by linarith only [hGlo]) hGhi
    intro b hb hb'
    exact no₃ b hb.le hb'.le
  have hF₀ : F (16/15)≤16/15-A := by
    have H := hu A (16/15) hA1
    rwa [hz A le_rfl,sub_zero] at H
  have hmid : F G≤F (59/54) := by
    by_contra! hGF
    obtain ⟨b,hb0,hb1,hbF,hbS⟩ :=
      exists_selected_first_profile_gap p (by norm_num : (0:ℝ)<59/54) hGlo hGF
    apply no_selected_of_modulus_score p n hn hdiv hN hbad (by linarith only [hb0]) _ hbS
    intro ht
    have h := four_first_three9 F b ht (by linarith only [hb0]) (by linarith only [hb1,hGhi,hc])
    have hbC : capR-3*b≤4/3 := by linarith only [hc,hb0]
    have HM := hm hbC
    rw [hF₃] at HM
    have hWidth := hu b G hb1
    rw [hbF,hF₄] at hWidth
    linarith only [h,hF₀,hWidth,HM,hGr,hc,hA0,hb0]
  have hGmass : F G≤16/15-A := by
    rw [hF₄] at hmid
    exact hmid.trans hF₀
  by_cases hV : V≤4/3
  · have H := hm hV
    rw [hF₃] at H
    linarith only [H,hw,hGmass,hA0]
  · have H := repeated_shifted_fixedWindow_endpoint_bound p n a 8 (by decide)
      (U:=4/3) (V:=V) (by norm_num) (lt_of_not_ge hV).le hn ha hN hA
    change 8*(F V-F (4/3))≤ max (targetR-A-8*(4/3)) (8*V-(targetR-A)) at H
    have HMax : max (targetR-A-8*(4/3)) (8*V-(targetR-A))≤64/125 := by
      apply max_le <;> linarith only [hVr,hc,hnR,hA0]
    have H' : F V-F (4/3)≤8/125 := by linarith only [H.trans HMax]
    rw [hF₃] at H'
    linarith only [hw,hGmass,H',hA0,hA1]

theorem four_high_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (hA0 : 11/10≤A) (hA1 : 4*A≤capR) : F capR≤1 := by
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  have h0 : 0<A := by linarith only [hA0]
  have h := four_first_three9 F A hT (by linarith only [hA0]) (by linarith only [h0,hA1])
  have H := repeated_fixedWindow_endpoint_bound p n 10 (by decide)
    (U:=A) (V:=capR-3*A) h0 (by linarith only [hA1]) hn hN
  change 10*(F (capR-3*A)-F A)≤ max (targetR-10*A) (10*(capR-3*A)-targetR) at H
  rw [max_eq_left (by linarith only [hc,hnR,hA0]),hz A le_rfl,sub_zero] at H
  linarith only [h,H,hA0,hnR]

end JSP000299.FourthCrossing
