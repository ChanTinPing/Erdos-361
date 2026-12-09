import JSP000299.ThirdCrossingQuotientClosure
import JSP000299.ThirdCrossingTwoLayers
import JSP000299.ThirdCrossingFourLayers
import JSP000299.SecondCrossingOriginal

open Filter Topology
namespace JSP000299.ThirdCrossing
open Certificates

theorem realized_upper
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ→ℕ) {A : ℝ}
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A)) : F capR≤1 := by
  let C := capR
  have hC : C=67/12 := rfl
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
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd
    (ha.mono (fun _ H => H.2.1)) hN hA
  by_cases hhalf : C≤2*A
  · exact oneLayer_of_quotient p n a A hn hd hN ha hA ht hz hhalf oneLayer_quotient_close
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
  · rw [hL3] at hlo hhi
    have hlo' : 3*A≤C := by norm_num at hlo; exact hlo
    have hhi' : C≤4*A := by norm_num at hhi; exact hhi
    by_cases hmid : A≤8/5
    · by_cases hh : A≤14/9
      · exact use_dual threeLow threeLow_valid F A ht hlo hhi hz
          (by norm_num [threeLow]; linarith only [hC,hhi']) (by norm_num [threeLow]; exact hh)
      · exact use_dual threeHigh threeHigh_valid F A ht hlo hhi hz
          (by norm_num [threeHigh]; exact le_of_not_ge hh) (by norm_num [threeHigh]; exact hmid)
    by_cases hhiA : 56/33≤A
    · exact threeLayer_high p n a A hn hd hN (ha.mono (fun _ H => H.2.1)) hA ht hz
        hlo' hhi' hhiA
    · exact threeLayers_low p n a A hn hd hN ha hA ht hz hlo' hhi'
        (le_of_not_ge hmid) (le_of_not_ge hhiA)
  by_cases hL4 : L=4
  · rw [hL4] at hlo hhi
    norm_num at hlo hhi
    exact four_layers p n A hN hn ht hz hlo hhi
  exact ordinary_layers_ge_five F A L (by omega) ht hz hu hlo hhi

end JSP000299.ThirdCrossing

namespace JSP000299
open Certificates

theorem thirdCrossing_profileUpper :
    ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F (67/220)≤3/55 := by
  have H := deep_profile_upper_at_unitCrossCutoff (3/55) ThirdCrossing.capR (by norm_num) (by
    intro S scale F p n a A hn hd ha hN hA
    norm_num [ThirdCrossing.targetR] at hN ⊢
    exact ThirdCrossing.realized_upper p n a hn hd ha hN hA)
  norm_num [ThirdCrossing.capR] at H
  exact H

theorem clipped_three_tenth_bands_saturated {c : ℝ} (hc : 3/10≤c) :
    clippedBandEnvelope 10 3 c=3/55 := by
  have hI : Finset.Icc 1 3=({1,2,3}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2,3}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/10≤c by linarith only [hc]),
    min_eq_right (show 1/5≤c by linarith only [hc]),min_eq_right hc]
  norm_num

/-- The complete cap interval from three tenths to one third. -/
theorem liminf_density_three_tenths_to_one_third
    {c : ℝ} (hc : 3/10≤c) (hc' : c≤1/3) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases he : c=3/10
  · subst c
    exact liminf_density_two_sevenths_to_three_tenths (by norm_num) le_rfl
  have hcL : 3/10<c := lt_of_le_of_ne hc (Ne.symm he)
  have hbench : benchmark c=max (3/55) (c-1/4) := by
    rw [benchmark,if_neg (show ¬1 ≤ c by linarith),if_pos (show c ≤ 1/2 by linarith),
      lowerHalf,if_neg (show ¬c≤1/4 by linarith),if_neg (show ¬c≤79/280 by linarith),
      if_neg (show ¬c≤2/7 by linarith),if_neg (show ¬c≤921/3080 by linarith),
      if_neg (not_le_of_gt hcL)]
    by_cases h : c≤67/220
    · rw [if_pos h,max_eq_left (by linarith only [h])]
    · rw [if_neg h,if_pos hc',max_eq_right (by linarith only [le_of_not_ge h])]
  rw [hbench]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := thirdCrossing_profileUpper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c≤67/220
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (67/220) c (le_of_not_ge h)]
  · intro ε hε
    have H₁ := eventually_density_lower_by_open_bands 10 3 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_three_tenth_bands_saturated hc] at H₁
    have H₂ := eventually_density_lower_by_open_band 3 (by decide) c ε hε
    rw [min_eq_left (by norm_num; exact hc')] at H₂
    have H₂' : ∀ᶠ n in atTop, c-1/4-ε≤density c n := H₂.mono (fun _ h => by
      norm_num at h ⊢
      linarith only [h])
    filter_upwards [H₁,H₂'] with n h₁ h₂
    rw [←max_sub_sub_right]
    exact max_le h₁ h₂

theorem liminf_density_third_crossing : Filter.liminf (density (67/220)) atTop=3/55 := by
  have H := liminf_density_three_tenths_to_one_third (c:=67/220) (by norm_num) (by norm_num)
  rw [show benchmark (67/220)=3/55 by norm_num [benchmark,lowerHalf]] at H
  exact H

theorem liminf_density_third_crossing_reflected :
    Filter.liminf (density (153/220)) atTop=1/4 := by
  rw [liminf_density_reflect_cap (by norm_num) (by norm_num),
    show (1:ℝ)-153/220=67/220 by norm_num,liminf_density_third_crossing]
  norm_num

theorem liminf_density_to_one_third {c : ℝ} (hc : 0<c) (h1 : c≤1/3) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases H : c≤3/10
  · exact liminf_density_to_three_tenths hc H
  · exact liminf_density_three_tenths_to_one_third (le_of_not_ge H) h1

theorem liminf_density_from_two_thirds {c : ℝ} (hc : 2/3≤c) (h1 : c<1) :
    Filter.liminf (density c) atTop=benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2≤c by linarith) h1,
    liminf_density_to_one_third (show 0<1-c by linarith) (show 1-c≤1/3 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1≤1-c by linarith),if_pos (show 1-c≤1/2 by linarith),
    if_neg (show ¬1≤c by linarith),if_neg (show ¬c≤1/2 by linarith)]
  ring

end JSP000299
