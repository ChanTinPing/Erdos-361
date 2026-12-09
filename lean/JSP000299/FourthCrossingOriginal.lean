import JSP000299.FourthCrossingTwoLayers
import JSP000299.FourthCrossingThreeLayers
import JSP000299.FourthCrossingFourLow
import JSP000299.FourthCrossingFourHard
import JSP000299.FourthCrossingFiveLayers
import JSP000299.ThirdCrossingOriginal

open Filter Topology
namespace JSP000299.FourthCrossing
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
  have hc : C=23/5 := rfl
  have hA0 : 0≤A := ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop
    (0:ℝ))).mono (fun _ hi => by positivity))
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  by_cases hAZ : A=0
  · rw [hAZ] at hA
    have H := shrinking_multiplicity_profile_bound p n a 5 (by decide) (C:=C)
      (by norm_num [hc]) (by norm_num [hc,targetR]) hA hN hn hd ha
    exact H.trans (by norm_num [hc])
  have hApos := lt_of_le_of_ne hA0 (Ne.symm hAZ)
  have hsel := ha.mono (fun _ H => H.2.1)
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd hsel hN hA
  by_cases hhalf : C≤2*A
  · by_cases hA3 : A≤3
    · exact one_score F A ht hhalf hA3 hz
    · by_cases H : C≤A
      · exact (hz C H).le.trans (by norm_num)
      · have E := repeated_fixedWindow_endpoint_bound p n 3 (by decide) (U:=A) (V:=C)
          hApos (lt_of_not_ge H).le hn hN
        rw [hz A le_rfl,sub_zero] at E
        change 3*F C≤ max (targetR-3*A) (3*C-targetR) at E
        have EH : max (targetR-3*A) (3*C-targetR)≤3 := by
          apply max_le <;> norm_num [hc,targetR] <;> linarith only [lt_of_not_ge hA3]
        exact (by linarith only [E,EH] : F C≤1)
  let L := ⌊C/A⌋₊
  have hL : 2≤L := Nat.le_floor ((le_div_iff₀ hApos).mpr (by push_cast; exact (lt_of_not_ge hhalf).le))
  have hlo : (L:ℝ)*A≤C := (le_div_iff₀ hApos).mp (Nat.floor_le (div_nonneg (by norm_num [hc]) hA0))
  have hhi : C≤((L:ℝ)+1)*A := ((div_lt_iff₀ hApos).mp (Nat.lt_floor_add_one (C/A))).le
  by_cases hL2 : L=2
  · rw [hL2] at hlo hhi; norm_num at hlo hhi
    exact twoLayers_score p n a A hn (hd 2 (by decide)) ha hN hA ht hz hlo hhi
  by_cases hL3 : L=3
  · rw [hL3] at hlo hhi; norm_num at hlo hhi
    exact threeLayers_score p n a A hn hd ha hN hA ht hhi hlo
  by_cases hL4 : L=4
  · rw [hL4] at hlo hhi; norm_num at hlo hhi
    by_cases hl : A≤132/125
    · exact low_four_score F A ht hm hu (by linarith only [hc,hhi]) (.inl hl) (hz _ (by linarith only [hhi]))
    by_cases hl' : A≤16/15
    · exact four_low_gap_score p n a A hn hd hsel hN hA ht hz (lt_of_not_ge hl).le hl'
    by_cases hl'' : A≤59/54
    · exact low_four_score F A ht hm hu (by linarith only [hc,hhi]) (.inr ⟨(lt_of_not_ge hl').le,hl''⟩) (hz _ (by linarith only [hhi]))
    by_cases hl''' : A≤11/10
    · exact four_hard_score p n a A hn (hd 2 (by decide)) ha hN hA ht (lt_of_not_ge hl'').le hl'''
    exact four_high_score p n A hn hN ht hz (lt_of_not_ge hl''').le hlo
  by_cases hL5 : L=5
  · rw [hL5] at hlo hhi; norm_num at hlo hhi
    exact fiveLayers_score p n a A hn hd ha hN hA ht hhi hlo
  exact ordinary_ge_six F A L (by omega) ht hz hu hlo hhi

end JSP000299.FourthCrossing

namespace JSP000299
open Certificates

theorem fourthCrossing_profileUpper :
    ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (23/60)≤1/12 := by
  have H := deep_profile_upper_at_unitCrossCutoff (1/12) FourthCrossing.capR (by norm_num) (by
    intro S scale F p n a A hn hd ha hN hA
    norm_num [FourthCrossing.targetR] at hN ⊢
    exact FourthCrossing.realized_upper p n a hn hd ha hN hA)
  norm_num [FourthCrossing.capR] at H
  exact H

theorem clipped_two_fifth_bands {c : ℝ} (hc : 1/3≤c) (hc' : c≤2/5) :
    clippedBandEnvelope 5 2 c=c-3/10 := by
  have hI : Finset.Icc 1 2=({1,2}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/5≤c by linarith only [hc]),min_eq_left hc']
  rw [max_eq_right (show 0≤c-1/3 by linarith only [hc])]
  norm_num <;> ring

/-- Complete cap interval from one third to two fifths, with sharp
uniform lower constructions and a physical crossing upper at 23/60. -/
theorem liminf_density_one_third_to_two_fifths
    {c : ℝ} (hc : 1/3≤c) (hc' : c≤2/5) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases he : c=1/3
  · subst c; exact liminf_density_to_one_third (by norm_num) le_rfl
  have hcL : 1/3<c := lt_of_le_of_ne hc (Ne.symm he)
  have hbench : benchmark c=max (1/12) (c-3/10) := by
    rw [benchmark,if_neg (show ¬1≤c by linarith),if_pos (show c≤1/2 by linarith),
      lowerHalf,if_neg (show ¬c≤1/4 by linarith),if_neg (show ¬c≤79/280 by linarith),
      if_neg (show ¬c≤2/7 by linarith),if_neg (show ¬c≤921/3080 by linarith),
      if_neg (show ¬c≤3/10 by linarith),if_neg (show ¬c≤67/220 by linarith),
      if_neg (not_le_of_gt hcL)]
    by_cases h : c≤23/60
    · rw [if_pos h,max_eq_left (by linarith only [h])]
    · rw [if_neg h,if_pos hc',max_eq_right (by linarith only [lt_of_not_ge h])]
  rw [hbench]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := fourthCrossing_profileUpper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c≤23/60
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (23/60) c (lt_of_not_ge h).le]
  · intro ε hε
    have h1 := eventually_density_lower_by_open_band 3 (by decide) c ε hε
    rw [min_eq_right (by norm_num; exact hc)] at h1
    have h1' : ∀ᶠ n in atTop, 1/12-ε≤density c n := h1.mono (fun _ h => by
      norm_num at h ⊢; linarith only [h])
    have h2 := eventually_density_lower_by_open_bands 5 2 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_two_fifth_bands hc hc'] at h2
    filter_upwards [h1',h2] with n ha hb
    rw [←max_sub_sub_right]
    exact max_le ha hb

theorem liminf_density_fourth_crossing :
    Filter.liminf (density (23/60)) atTop=1/12 := by
  have H := liminf_density_one_third_to_two_fifths (c:=23/60) (by norm_num) (by norm_num)
  rw [show benchmark (23/60)=1/12 by norm_num [benchmark,lowerHalf]] at H
  exact H

theorem liminf_density_fourth_crossing_reflected :
    Filter.liminf (density (37/60)) atTop=1/5 := by
  rw [liminf_density_reflect_cap (by norm_num) (by norm_num),
    show (1:ℝ)-37/60=23/60 by norm_num,liminf_density_fourth_crossing]
  norm_num

theorem liminf_density_to_two_fifths {c : ℝ} (hc : 0<c) (h1 : c≤2/5) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases H : c≤1/3
  · exact liminf_density_to_one_third hc H
  · exact liminf_density_one_third_to_two_fifths (lt_of_not_ge H).le h1

theorem liminf_density_from_three_fifths {c : ℝ} (hc : 3/5≤c) (h1 : c<1) :
    Filter.liminf (density c) atTop=benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2≤c by linarith) h1,
    liminf_density_to_two_fifths (show 0<1-c by linarith) (show 1-c≤2/5 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1≤1-c by linarith),if_pos (show 1-c≤1/2 by linarith),
    if_neg (show ¬1≤c by linarith),if_neg (show ¬c≤1/2 by linarith)]
  ring

end JSP000299
