import JSP000299.LowerBounds.IntervalLimit
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Nat.Factorial.Basic

open Filter Topology

namespace JSP000299
open Erdos361.Statement

theorem factorial_deeplyDivisible : DeeplyDivisible Nat.factorial := by
  constructor
  · exact tendsto_atTop.2 (fun b =>
      (eventually_ge_atTop b).mono (fun n hn => hn.trans (Nat.self_le_factorial n)))
  · intro d hd
    exact (eventually_ge_atTop d).mono (fun n hn => Nat.dvd_factorial hd hn)

/-- Extract an exact liminf from a uniform eventual lower bound and one
subsequence attaining it. Used with deeply divisible indices on the upper side. -/
theorem liminf_eq_of_eventual_lower_and_subsequence
    (v : ℕ → ℝ) (L U : ℝ) (hU : ∀ᶠ n in atTop, v n ≤ U)
    (hLower : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ v n)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hsub : Tendsto (fun k => v (u k)) atTop (𝓝 L)) :
    Filter.liminf v atTop = L := by
  apply le_antisymm
  · exact liminf_le_of_le (isBoundedUnder_of_eventually_ge (hLower 1 (by norm_num)))
      (fun _ ha => ge_of_tendsto hsub (hu.eventually ha))
  · by_contra! h
    have hp : 0 < (L - Filter.liminf v atTop) / 2 := by linarith
    have hh := le_liminf_of_le (isBoundedUnder_of_eventually_le hU).isCoboundedUnder_ge
      (hLower _ hp)
    linarith

/-- Interface for the final all-real-cap theorem: the global lower constructions
and the deeply divisible upper-limit calculations suffice. -/
theorem exactLiminf_of_deepExact_and_lower (hDeep : DeepExact)
    (hLower : ∀ c : ℝ, 0 < c → ∀ ε > 0, ∀ᶠ n in atTop, benchmark c - ε ≤ density c n) :
    ExactLiminf := by
  intro c hc
  exact liminf_eq_of_eventual_lower_and_subsequence (density c) (benchmark c) c
    (Eventually.of_forall (density_le_cap hc.le)) (hLower c hc)
    Nat.factorial factorial_deeplyDivisible.1 (hDeep c Nat.factorial hc factorial_deeplyDivisible)

end JSP000299
