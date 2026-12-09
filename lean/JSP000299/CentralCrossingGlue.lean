import JSP000299.ProfileToOriginal
import JSP000299.Certificates.CentralRealization
import JSP000299.LowerBounds.IntervalBandAsymptotics
import JSP000299.SmallCapBandLower
import JSP000299.OriginalCapReflection
import JSP000299.RegularCap

open Filter Topology
namespace JSP000299
open Certificates

theorem clipped_three_seventh_bands_saturated {c : ℝ} (hc : 3/7≤c) :
    clippedBandEnvelope 7 3 c=3/28 := by
  have hI : Finset.Icc 1 3=({1,2,3}:Finset ℕ) := by decide
  unfold clippedBandEnvelope
  rw [hI]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2,3}:Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),Finset.sum_singleton]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  rw [min_eq_right (show 1/7≤c by linarith only [hc]),
    min_eq_right (show 2/7≤c by linarith only [hc]),min_eq_right hc]
  norm_num

/-- This assembly theorem is conditional only on the genuine S9 profile
bound at its single sharp crossing. It is not used to infer that bound. -/
theorem liminf_density_three_sevenths_to_half_of_profile
    (upper : ∀ F : ℝ→ℝ,DeepSemigroupProfile F→F (37/84)≤3/28)
    {c : ℝ} (hc : 3/7≤c) (hc' : c≤1/2) :
    Filter.liminf (density c) atTop=benchmark c := by
  have Hb : benchmark c=max (3/28) (c-1/3) := by
    rw [benchmark,if_neg (show ¬1≤c by linarith),if_pos hc',
      lowerHalf,if_neg (show ¬c≤1/4 by linarith),if_neg (show ¬c≤79/280 by linarith),
      if_neg (show ¬c≤2/7 by linarith),if_neg (show ¬c≤921/3080 by linarith),
      if_neg (show ¬c≤3/10 by linarith),if_neg (show ¬c≤67/220 by linarith),
      if_neg (show ¬c≤1/3 by linarith),if_neg (show ¬c≤23/60 by linarith),
      if_neg (show ¬c≤2/5 by linarith),if_neg (show ¬c≤59/140 by linarith)]
    by_cases h1 : c≤3/7
    · have H := le_antisymm h1 hc
      subst c
      norm_num
    · rw [if_neg h1]
      by_cases h2 : c≤37/84
      · rw [if_pos h2,max_eq_left (by linarith only [h2])]
      · rw [if_neg h2,max_eq_right (by linarith only [lt_of_not_ge h2])]
  rw [Hb]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := upper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c≤37/84
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (37/84) c (lt_of_not_ge h).le]
  · intro ε hε
    have H₁ := eventually_density_lower_by_open_bands 7 3 (by decide) (by decide)
      c (by linarith) ε hε
    rw [clipped_three_seventh_bands_saturated hc] at H₁
    have H₂ := eventually_density_lower_by_open_band 2 (by decide) c ε hε
    have H₂' : ∀ᶠ n in atTop,c-1/3-ε≤density c n := H₂.mono (fun _ H=>by
      norm_num at H
      rcases H with H|H <;> linarith only [H,hc'])
    filter_upwards [H₁,H₂'] with n h₁ h₂
    rw [←max_sub_sub_right]
    exact max_le h₁ h₂

theorem exactLiminf_of_lower_half
    (h : ∀ c : ℝ,0<c→c≤1/2→Filter.liminf (density c) atTop=benchmark c) : ExactLiminf := by
  intro c hc
  by_cases hlarge : 1≤c
  · exact liminf_density_eq_benchmark_cge_one c hlarge
  by_cases hhalf : c≤1/2
  · exact h c hc hhalf
  have hc1 : c<1 := lt_of_not_ge hlarge
  have hc2 : 1/2<c := lt_of_not_ge hhalf
  rw [liminf_density_reflect_cap hc2.le hc1,
    h (1-c) (by linarith only [hc1]) (by linarith only [hc2])]
  unfold benchmark
  rw [if_neg hlarge,if_neg hhalf,if_neg (show ¬1≤1-c by linarith only [hc]),
    if_pos (show 1-c≤1/2 by linarith only [hc2])]
  ring

theorem exactLiminf_of_last_crossing
    (small : ∀ c : ℝ,0<c→c≤3/7→Filter.liminf (density c) atTop=benchmark c)
    (upper : ∀ F : ℝ→ℝ,DeepSemigroupProfile F→F (37/84)≤3/28) :
    ExactLiminf := by
  apply exactLiminf_of_lower_half
  intro c hc hh
  by_cases H : c≤3/7
  · exact small c hc H
  · exact liminf_density_three_sevenths_to_half_of_profile upper (lt_of_not_ge H).le hh

end JSP000299
