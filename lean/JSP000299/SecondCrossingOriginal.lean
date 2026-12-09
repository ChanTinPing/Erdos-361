import JSP000299.SecondCrossingCentered
import JSP000299.SecondCrossingTwoLayers
import JSP000299.FirstCrossingInterval
import JSP000299.SmallCapReflectedQuarter

open Filter Topology

namespace JSP000299.SecondCrossing
open Certificates

/-- Complete real profile upper bound in normalized units at the actual
second crossing, with both physical residuals discharged. -/
theorem realized_upper
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A)) : F capR≤1 := by
  let C := capR
  let N := targetR
  have hC : C=307/55 := rfl
  have hT : N=56/3 := rfl
  have hA0 : 0≤A := ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop
    (0:ℝ))).mono (fun _ hi => by positivity))
  obtain ⟨_,_,hu⟩ := realized_standard_prefix_bounds p
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  by_cases hAZ : A=0
  · rw [hAZ] at hA
    have H := shrinking_multiplicity_profile_bound p n a 6 (by decide) (C:=C)
      (by norm_num [hC]) (by norm_num [hC,targetR]) hA hN hn hd ha
    exact H.trans (by norm_num [hC])
  have hApos := lt_of_le_of_ne hA0 (Ne.symm hAZ)
  by_cases hbig : C≤A
  · rw [hz C hbig]; norm_num
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd
    (ha.mono (fun _ H => H.2.1)) hN hA
  by_cases hhalf : C≤2*A
  · by_cases h4 : A≤4
    · have H := adjustable_singleLayer_bound F N C A A 4 (by decide) (by norm_num [hT]) (by norm_num [hC])
        ht hz hu (Or.inl (by linarith))
      exact H.trans (max_le (by norm_num; linarith only [h4]) (by norm_num [hC,hT]))
    · have H := repeated_fixedWindow_endpoint_bound p n 4 (by decide) (U:=A) (V:=C)
        hApos (le_of_lt (lt_of_not_ge hbig)) hn hN
      rw [hz A le_rfl,sub_zero] at H
      change 4*F C≤ max (N-4*A) (4*C-N) at H
      have hK : max (N-4*A) (4*C-N)≤4 := max_le (by linarith only [hT,h4]) (by norm_num [hC,hT])
      linarith only [H.trans hK]
  let L := ⌊C/A⌋₊
  have hL : 2≤L := Nat.le_floor ((le_div_iff₀ hApos).mpr (by push_cast; exact (lt_of_not_ge hhalf).le))
  have hlo : (L:ℝ)*A≤C := (le_div_iff₀ hApos).mp (Nat.floor_le (div_nonneg (by norm_num [hC]) hA0))
  have hhi : C≤((L:ℝ)+1)*A := ((div_lt_iff₀ hApos).mp (Nat.lt_floor_add_one (C/A))).le
  by_cases hL2 : L=2
  · rw [hL2] at hlo hhi
    norm_num at hlo hhi
    exact twoLayers_outer_from_residual p n a A hn hd hN (ha.mono (fun _ H => H.2.1)) hA ht hz
      hlo hhi (twoLayers_hard p n a A hn (hd 2 (by decide)) ha hN hA)
  by_cases hL3 : L=3
  · by_cases hβ : A≤5/3
    · exact ordinary_layers F A L (by omega) ht hz hu hlo hhi (fun _ => hβ)
    rw [hL3] at hlo hhi
    norm_num at hlo hhi
    by_cases htop : 58/33≤A
    · exact threeLayer_high p n a A hn hd hN (ha.mono (fun _ H => H.2.1)) hA ht hz hlo hhi htop
    · exact threeLayers_low_of_centered p n a A hn hd hN ha hA ht hz hlo hhi
        (le_of_not_ge hβ) (le_of_not_ge htop) centered_bands_close
  exact ordinary_layers F A L (by omega) ht hz hu hlo hhi (fun H => (hL3 H).elim)

end JSP000299.SecondCrossing

namespace JSP000299
open Certificates

/-- Transfer from the physical profile to the original distinct-subset
problem at the second exact nonreciprocal crossing. -/
theorem secondCrossing_profileUpper :
    ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F (921/3080)≤3/56 := by
  have H := deep_profile_upper_at_unitCrossCutoff (3/56) SecondCrossing.capR (by norm_num) (by
    intro S scale F p n a A hn hd ha hN hA
    norm_num [SecondCrossing.targetR] at hN ⊢
    exact SecondCrossing.realized_upper p n a hn hd ha hN hA)
  norm_num [SecondCrossing.capR] at H
  exact H

theorem clipped_two_seventh_bands {c : ℝ} (hc : 2/7≤c) :
    clippedBandEnvelope 7 2 c=3/56 := by
  have hI : Finset.Icc 1 2=({1,2}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/7≤c by linarith only [hc]),min_eq_right hc]
  norm_num

theorem clipped_three_tenth_bands {c : ℝ} (hc : 2/7≤c) (hC : c≤3/10) :
    clippedBandEnvelope 10 3 c=c-27/110 := by
  have hI : Finset.Icc 1 3=({1,2,3}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2,3}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/10≤c by linarith only [hc]),
    min_eq_right (show 1/5≤c by linarith only [hc]),min_eq_left hC]
  rw [max_eq_right (by norm_num : (0:ℝ)≤1/10-1/11),
    max_eq_right (by norm_num : (0:ℝ)≤1/5-2/11),
    max_eq_right (by linarith only [hc] : (0:ℝ)≤c-3/11)]
  ring

/-- Exact result on the full real cap interval between 2/7 and 3/10. -/
theorem liminf_density_two_sevenths_to_three_tenths
    {c : ℝ} (hc : 2/7≤c) (hc' : c≤3/10) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases he : c=2/7
  · subst c
    exact liminf_density_quarter_to_two_sevenths (by norm_num) le_rfl
  have hcL : 2/7<c := lt_of_le_of_ne hc (Ne.symm he)
  have hbench : benchmark c=max (3/56) (c-27/110) := by
    rw [benchmark,if_neg (show ¬1 ≤ c by linarith),if_pos (show c ≤ 1/2 by linarith),
      lowerHalf,if_neg (show ¬c≤1/4 by linarith),if_neg (show ¬c≤79/280 by linarith),
      if_neg (not_le_of_gt hcL)]
    by_cases h : c≤921/3080
    · rw [if_pos h,max_eq_left (by linarith only [h])]
    · rw [if_neg h,if_pos hc',max_eq_right (by linarith only [le_of_not_ge h])]
  rw [hbench]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := secondCrossing_profileUpper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c≤921/3080
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (921/3080) c (le_of_not_ge h)]
  · intro ε hε
    have H₁ := eventually_density_lower_by_open_bands 7 2 (by decide) (by decide)
      c (by linarith) ε hε
    have H₂ := eventually_density_lower_by_open_bands 10 3 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_two_seventh_bands hc] at H₁
    rw [clipped_three_tenth_bands hc hc'] at H₂
    filter_upwards [H₁,H₂] with n h₁ h₂
    rw [←max_sub_sub_right]
    exact max_le h₁ h₂

theorem liminf_density_second_crossing : Filter.liminf (density (921/3080)) atTop=3/56 := by
  have H := liminf_density_two_sevenths_to_three_tenths (c:=921/3080) (by norm_num) (by norm_num)
  rw [show benchmark (921/3080)=3/56 by norm_num [benchmark,lowerHalf]] at H
  exact H

theorem liminf_density_seven_tenths_to_five_sevenths
    {c : ℝ} (hc : 7/10≤c) (hc' : c≤5/7) :
    Filter.liminf (density c) atTop=benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2≤c by linarith) (show c<1 by linarith),
    liminf_density_two_sevenths_to_three_tenths (show 2/7≤1-c by linarith) (show 1-c≤3/10 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1≤1-c by linarith),if_pos (show 1-c≤1/2 by linarith),
    if_neg (show ¬1≤c by linarith),if_neg (show ¬c≤1/2 by linarith)]
  ring


theorem liminf_density_second_crossing_reflected :
    Filter.liminf (density (2159/3080)) atTop=14/55 := by
  rw [liminf_density_reflect_cap (by norm_num) (by norm_num),
    show (1:ℝ)-2159/3080=921/3080 by norm_num,liminf_density_second_crossing]
  norm_num

/-- First three tenths: no exceptional real cap remains in this range. -/
theorem liminf_density_to_three_tenths {c : ℝ} (hc : 0<c) (h : c≤3/10) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases H : c≤1/4
  · exact liminf_density_to_one_quarter hc H
  by_cases H' : c≤2/7
  · exact liminf_density_quarter_to_two_sevenths (le_of_not_ge H) H'
  · exact liminf_density_two_sevenths_to_three_tenths (le_of_not_ge H') h

theorem liminf_density_from_seven_tenths {c : ℝ} (hc : 7/10≤c) (h : c<1) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases H : c≤5/7
  · exact liminf_density_seven_tenths_to_five_sevenths hc H
  by_cases H' : c≤3/4
  · exact liminf_density_five_sevenths_to_three_quarters (le_of_not_ge H) H'
  · exact liminf_density_from_three_quarters (le_of_not_ge H') h

end JSP000299
