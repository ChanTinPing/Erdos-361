import JSP000299.Certificates.CentralRules
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Ring
open scoped BigOperators

namespace JSP000299.Certificates

/-- A true ordinary Apéry ladder telescopes for every starting threshold,
with no need for the final shifted threshold to be positive. -/
theorem apery_ladder_sum (F : ℝ→ℝ) (A U : ℝ) (L : ℕ) :
    (∑ i∈Finset.range L, aperyMass F A (U-(i:ℝ)*A)) =
      F U-F (U-(L:ℝ)*A) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,ih,aperyMass,Nat.cast_succ]
    have he : U-(L:ℝ)*A-A=U-((L:ℝ)+1)*A := by ring
    rw [he]
    ring

/-- The same-phase budget holds with the true physical capacity of the
top slice, not merely its length. It applies to any finite subset of
translated slices, even if the original tail has not vanished. -/
theorem apery_aligned_difference_le_physical
    {F : ℝ→ℝ} {A U V : ℝ} (hF : Monotone F) (hR : Monotone (aperyMass F A))
    (hUV : V≤U) (I : Finset ℕ) (L : ℕ) (hI : I⊆Finset.range L) :
    (∑ i∈I, (aperyMass F A (U-(i:ℝ)*A)-aperyMass F A (V-(i:ℝ)*A))) ≤ F U-F V := by
  calc
    _ ≤ ∑ i∈Finset.range L, (aperyMass F A (U-(i:ℝ)*A)-aperyMass F A (V-(i:ℝ)*A)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hI (fun i _ _ => sub_nonneg.mpr (hR (sub_le_sub_right hUV _)))
    _ = F U-F V-(F (U-(L:ℝ)*A)-F (V-(L:ℝ)*A)) := by
      rw [Finset.sum_sub_distrib,apery_ladder_sum,apery_ladder_sum]
      ring
    _ ≤ F U-F V := sub_le_self _ (sub_nonneg.mpr (hF (sub_le_sub_right hUV _)))

end JSP000299.Certificates
