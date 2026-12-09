import JSP000299.SmallCapBandLower
import JSP000299.ProfileToOriginal
import JSP000299.Certificates.CentralRealization

open Filter Topology
namespace JSP000299
open Certificates

/-- For an integer m ≥ 5, a single actual crossing profile upper theorem
proves the exact liminf throughout its closed neighboring real interval.
At the shared reciprocal endpoint the formula is independent of which
neighboring interval is used. -/
theorem liminf_density_of_small_cap_crossing_profile
    (m : ℕ) (hm : 5 ≤ m) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h₁ : 1/(m:ℝ) ≤ c) (h₂ : c ≤ 1/((m:ℝ)-1))
    (hup : ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (smallCrossCap m) ≤ smallCrossValue m) :
    Filter.liminf (density c) atTop = max (smallCrossValue m) (c-1/(m:ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcross : smallCrossCap m-1/(m:ℝ)=smallCrossValue m := by
    unfold smallCrossCap smallCrossValue
    field_simp
    <;> ring
  apply liminf_density_eq_of_profile_upper_and_lower hc hc1
  · intro F hprofile
    have hupper := hup F hprofile
    obtain ⟨u,S,_,_,p⟩ := hprofile
    obtain ⟨hmF,_,hunit⟩ := realized_standard_prefix_bounds p
    by_cases h : c ≤ smallCrossCap m
    · exact ((hmF h).trans hupper).trans (le_max_left _ _)
    · have H := hunit (smallCrossCap m) c (le_of_not_ge h)
      apply le_trans _ (le_max_right _ _)
      linarith only [H,hupper,hcross]
  · intro ε hε
    have H₁ := eventually_density_lower_by_open_band m (by omega) c ε hε
    have H₂ := eventually_density_lower_by_open_band (m-1) (by omega) c ε hε
    rw [min_eq_right h₁] at H₁
    have hc₂ : c ≤ 1/((m-1 : ℕ):ℝ) := by simpa only [Nat.cast_sub hm1,Nat.cast_one] using h₂
    rw [min_eq_left hc₂,Nat.cast_sub hm1,Nat.cast_one,sub_add_cancel] at H₂
    have hval : 1/(m:ℝ)-1/((m:ℝ)+1)=smallCrossValue m := by
      unfold smallCrossValue
      field_simp
      <;> ring
    rw [hval] at H₁
    filter_upwards [H₁,H₂] with n h₁' h₂'
    rw [←max_sub_sub_right]
    exact max_le h₁' h₂'

end JSP000299
