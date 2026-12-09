import JSP000299.CapArithmetic
import JSP000299.RothTransfer

namespace JSP000299
open Erdos361.Statement

/-- The finite family with no representation of the target even allowing repetitions. -/
noncomputable def repeatAvoiders (M n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 M).powerset.filter (fun A => n ∉ AddSubmonoid.closure (↑A : Set ℕ))

noncomputable def repeatExtremum (M n : ℕ) : ℕ :=
  (repeatAvoiders M n).sup Finset.card

private theorem repeatExtremum_ge_card {M n : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hav : n ∉ AddSubmonoid.closure (↑A : Set ℕ)) : A.card ≤ repeatExtremum M n := by
  classical
  apply Finset.le_sup
  simp only [repeatAvoiders, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA, hav⟩

theorem repeatExtremum_le_extremum (M n : ℕ) : repeatExtremum M n ≤ extremum M n := by
  classical
  apply Finset.sup_le
  intro A hA
  simp only [repeatAvoiders, Finset.mem_filter, Finset.mem_powerset] at hA
  exact extremum_ge_card A hA.1 (avoids_of_subset_submonoid n _ hA.2 A
    (fun _ hx => AddSubmonoid.subset_closure hx))

/-- Uniform finite compare-and-transfer estimate, including moving integer caps. -/
theorem extremum_le_repeatExtremum_plus_error (n M m : ℕ) (hn : 0 < n) (hM : M ≤ n)
    (hm : 1 ≤ m) :
    extremum M n ≤ repeatExtremum M n + n / (m + 1) + (36 * m + 2) * rothNumberNat (n + 1) := by
  classical
  apply Finset.sup_le
  intro A hA
  simp only [Avoiders, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨G, hG, havoid, hcount⟩ := large_repeat_avoiding_core n M m hn hM hm A hA.1 hA.2
  have hlower := repeatExtremum_ge_card G (hG.trans hA.1) havoid
  omega

/-- For every positive error tolerance, the distinct-element extremum differs
from the repeated-sum extremum by at most that error times the target, uniformly
for all caps up to the target. -/
theorem uniform_distinct_to_repeat (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ M : ℕ, M ≤ n →
      (extremum M n : ℝ) ≤ (repeatExtremum M n : ℝ) + ε * (n : ℝ) := by
  let m : ℕ := ⌈(2 : ℝ) / ε⌉₊ + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h2ε : (2 : ℝ) / ε ≤ ((m + 1 : ℕ) : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(2 : ℝ) / ε⌉₊ ≤ m + 1 by dsimp [m]; omega)
  have hdiv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hmpos).2
    have hlarge := (div_le_iff₀ hε).1 h2ε
    nlinarith
  obtain ⟨N, hN⟩ := roth_small_nat (36 * m + 2) ε hε
  refine ⟨N + 1, fun n hn M hM => ?_⟩
  have hroth := hN n (by omega)
  have hexact := extremum_le_repeatExtremum_plus_error n M m (by omega) hM hm
  have hexact' : (extremum M n : ℝ) ≤ (repeatExtremum M n : ℝ) +
      ((n / (m + 1) : ℕ) : ℝ) + (↑(36 * m + 2) : ℝ) * ↑(rothNumberNat (n + 1)) := by
    exact_mod_cast hexact
  have hcap : ((n / (m + 1) : ℕ) : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    calc
      ((n / (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        apply (le_div_iff₀ hmpos).2
        exact_mod_cast Nat.div_mul_le_self n (m + 1)
      _ = (1 / ((m + 1 : ℕ) : ℝ)) * (n : ℝ) := by ring
      _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
  linarith

end JSP000299
