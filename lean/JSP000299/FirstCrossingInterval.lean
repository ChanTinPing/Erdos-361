import JSP000299.FirstCrossingOriginal
import JSP000299.SmallCapQuarter
import JSP000299.LowerBounds.IntervalBandAsymptotics
import JSP000299.Certificates.CentralRealization

open Filter Topology
namespace JSP000299
open Certificates

/-- Interpolate the true profile bound at 79/280 using the exact
original two-band lower construction on its right. -/
theorem liminf_density_quarter_to_two_sevenths
    {c : ℝ} (hc : 1/4 ≤ c) (hc' : c ≤ 2/7) :
    Filter.liminf (density c) atTop = benchmark c := by
  by_cases he : c=1/4
  · subst c
    exact liminf_density_to_one_quarter (by norm_num) (by norm_num)
  have hcL : 1/4 < c := lt_of_le_of_ne hc (Ne.symm he)
  have hbench : benchmark c=max (1/20) (c-13/56) := by
    rw [benchmark,if_neg (show ¬1 ≤ c by linarith),if_pos (show c ≤ 1/2 by linarith),
      lowerHalf,if_neg (not_le_of_gt hcL)]
    by_cases h : c ≤ 79/280
    · rw [if_pos h,max_eq_left (by linarith)]
    · rw [if_neg h,if_pos hc',max_eq_right (by linarith)]
  rw [hbench]
  apply liminf_density_eq_of_profile_upper_and_lower (by linarith) (by linarith)
  · intro F hF
    have H := firstCrossing_profileUpper F hF
    obtain ⟨n,S,_,_,p⟩ := hF
    obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
    by_cases h : c ≤ 79/280
    · exact ((hm h).trans H).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [H,hu (79/280) c (le_of_not_ge h)]
  · intro ε hε
    have H₁ := eventually_density_lower_by_open_band 4 (by decide) c ε hε
    rw [min_eq_right (by norm_num; exact hc)] at H₁
    have H₁' : ∀ᶠ n in atTop, (1:ℝ)/20-ε≤density c n := H₁.mono (fun _ h => by
      norm_num at h ⊢
      linarith only [h])
    have H₂ := eventually_density_lower_by_open_bands 7 2 (by decide) (by decide)
      c (by linarith) ε hε
    have henv : clippedBandEnvelope 7 2 c = c-13/56 := by
      have heq : Finset.Icc 1 2 = ({1,2}:Finset ℕ) := by decide
      unfold clippedBandEnvelope
      rw [heq]
      simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton]
      norm_num only [Nat.cast_ofNat,Nat.cast_one]
      rw [min_eq_right (show 1/7 ≤ c by linarith),min_eq_left hc']
      rw [max_eq_right (by norm_num : (0:ℝ) ≤ 1/7-1/8),
        max_eq_right (by linarith : (0:ℝ) ≤ c-1/4)]
      ring
    rw [henv] at H₂
    filter_upwards [H₁',H₂] with n h₁ h₂
    rw [←max_sub_sub_right]
    exact max_le h₁ h₂

/-- The whole complementary real interval, by the proven original
liminf reflection identity rather than a second parity argument. -/
theorem liminf_density_five_sevenths_to_three_quarters
    {c : ℝ} (hc : 5/7 ≤ c) (hc' : c ≤ 3/4) :
    Filter.liminf (density c) atTop=benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2 ≤ c by linarith) (show c < 1 by linarith),
    liminf_density_quarter_to_two_sevenths (show 1/4 ≤ 1-c by linarith) (show 1-c ≤ 2/7 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1 ≤ 1-c by linarith),if_pos (show 1-c ≤ 1/2 by linarith),
    if_neg (show ¬1 ≤ c by linarith),if_neg (show ¬c ≤ 1/2 by linarith)]
  ring

end JSP000299
