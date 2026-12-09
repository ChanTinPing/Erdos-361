import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Exact dual certificates for a normalized Apéry box

The real variables satisfy hypotheses supplied by the eventual combinatorial proof.
Rows, weights, and both bound endpoints are rational. Every numerical inequality
used by the checker is assessed in the kernel, not by the float LP that found it.

Unlike a checker that requires exact coordinate cancellation, this one charges
an uncovered positive objective coefficient using the actual bound xᵢ ≤ β.
The final remaining affine function of β is checked at both endpoints.
-/

open scoped BigOperators

namespace JSP000299.Certificates

structure AffineDual (m n : ℕ) where
  coeff : Fin m → Fin n → ℚ
  betaCoeff : Fin m → ℚ
  rhs : Fin m → ℚ
  weight : Fin m → ℚ
  objective : Fin n → ℚ
  low : ℚ
  high : ℚ

namespace AffineDual

variable {m n : ℕ}

def column (d : AffineDual m n) (i : Fin n) : ℚ :=
  ∑ j, d.weight j * d.coeff j i

def combinedBeta (d : AffineDual m n) : ℚ :=
  ∑ j, d.weight j * d.betaCoeff j

def combinedRhs (d : AffineDual m n) : ℚ :=
  ∑ j, d.weight j * d.rhs j

def missing (d : AffineDual m n) (i : Fin n) : ℚ :=
  max 0 (d.objective i - d.column i)

def residualSlope (d : AffineDual m n) : ℚ :=
  (∑ i, d.missing i) - d.combinedBeta

def upper (d : AffineDual m n) : ℚ :=
  d.combinedRhs + max (d.residualSlope * d.low) (d.residualSlope * d.high)

def Verified (d : AffineDual m n) (bound : ℚ) : Prop :=
  (∀ j, 0 ≤ d.weight j) ∧ d.upper ≤ bound

instance (d : AffineDual m n) (bound : ℚ) : Decidable (d.Verified bound) := by
  unfold Verified
  infer_instance

def Feasible (d : AffineDual m n) (β : ℝ) (x : Fin n → ℝ) : Prop :=
  (d.low : ℝ) ≤ β ∧ β ≤ (d.high : ℝ) ∧
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ β) ∧
    ∀ j, (∑ i, (d.coeff j i : ℝ) * x i) + (d.betaCoeff j : ℝ) * β ≤ d.rhs j

def value (d : AffineDual m n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (d.objective i : ℝ) * x i

private theorem sum_weighted_dot
    (w : Fin m → ℝ) (a : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ j, w j * (∑ i, a j i * x i)) =
      (∑ i, (∑ j, w j * a j i) * x i) := by
  calc
    _ = (∑ j : Fin m, ∑ i : Fin n, (w j * a j i) * x i) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = (∑ i : Fin n, ∑ j : Fin m, (w j * a j i) * x i) := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

private theorem mul_le_endpoint_max {s l β u : ℝ} (hl : l ≤ β) (hu : β ≤ u) :
    s * β ≤ max (s * l) (s * u) := by
  rcases le_total 0 s with hs | hs
  · exact (mul_le_mul_of_nonneg_left hu hs).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hl hs).trans (le_max_left _ _)

/-- A rational weighted sum of real rows, including missing objective mass and
an arbitrary affine residual in the chamber parameter. -/
theorem sound_upper {d : AffineDual m n} {β : ℝ} {x : Fin n → ℝ}
    (hweights : ∀ j, 0 ≤ d.weight j) (h : d.Feasible β x) :
    d.value x ≤ (d.upper : ℝ) := by
  rcases h with ⟨hl, hu, hx₀, hxβ, hrows⟩
  have hw (j : Fin m) : (0 : ℝ) ≤ (d.weight j : ℝ) := by
    exact_mod_cast hweights j
  have hlin : (∑ i, (d.column i : ℝ) * x i) + (d.combinedBeta : ℝ) * β
      ≤ (d.combinedRhs : ℝ) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hrows j) (hw j))
    have hcombine :
        (∑ j : Fin m, (d.weight j : ℝ) *
          ((∑ i, (d.coeff j i : ℝ) * x i) + (d.betaCoeff j : ℝ) * β))
        = (∑ i, (d.column i : ℝ) * x i) + (d.combinedBeta : ℝ) * β := by
      simp only [mul_add, Finset.sum_add_distrib, sum_weighted_dot]
      congr 1
      · simp [column]
      · simp [combinedBeta, Finset.sum_mul, mul_assoc]
    rw [hcombine] at h
    simpa [combinedRhs] using h
  have hlocal (i : Fin n) : (d.objective i : ℝ) * x i
      ≤ (d.column i : ℝ) * x i + (d.missing i : ℝ) * β := by
    have hr₀ : (0 : ℝ) ≤ (d.missing i : ℝ) := by
      exact_mod_cast (le_max_left 0 (d.objective i - d.column i))
    have hr : (d.objective i : ℝ) - (d.column i : ℝ) ≤ (d.missing i : ℝ) := by
      exact_mod_cast (le_max_right 0 (d.objective i - d.column i))
    have h₁ := mul_le_mul_of_nonneg_right hr (hx₀ i)
    have h₂ := mul_le_mul_of_nonneg_left (hxβ i) hr₀
    rw [sub_mul] at h₁
    linarith only [h₁, h₂]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ ↦ hlocal i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  have he := mul_le_endpoint_max (s := (d.residualSlope : ℝ)) hl hu
  have hupper : (d.upper : ℝ) =
      (d.combinedRhs : ℝ) + max ((d.residualSlope : ℝ) * (d.low : ℝ))
        ((d.residualSlope : ℝ) * (d.high : ℝ)) := by
    simp only [upper, Rat.cast_add, Rat.cast_max, Rat.cast_mul]
  rw [show (d.residualSlope : ℝ) =
      (∑ i, (d.missing i : ℝ)) - (d.combinedBeta : ℝ) by
        simp only [residualSlope, Rat.cast_sub, Rat.cast_sum]] at he
  rw [sub_mul] at he
  rw [value, hupper]
  -- Keep the exact endpoint maximum in he and avoid replacing its arguments.
  have hcap :
      (∑ i, (d.missing i : ℝ)) * β - (d.combinedBeta : ℝ) * β
        ≤ max ((d.residualSlope : ℝ) * (d.low : ℝ))
            ((d.residualSlope : ℝ) * (d.high : ℝ)) := by
    simpa only [residualSlope, Rat.cast_sub, Rat.cast_sum] using he
  linarith only [hlin, hs, hcap]

theorem sound {d : AffineDual m n} {bound : ℚ}
    (certificate : d.Verified bound) {β : ℝ} {x : Fin n → ℝ}
    (h : d.Feasible β x) : d.value x ≤ (bound : ℝ) :=
  (sound_upper certificate.1 h).trans (by exact_mod_cast certificate.2)

/-- Farkas contradiction: the same exact checker works with zero objective and
strictly negative bound, including harmless adverse coefficient residuals. -/
theorem infeasible {d : AffineDual m n} {bound : ℚ}
    (certificate : d.Verified bound) (hobj : ∀ i, d.objective i = 0)
    (hnegative : bound < 0) (β : ℝ) (x : Fin n → ℝ) :
    ¬ d.Feasible β x := by
  intro h
  have hs := sound certificate h
  simp only [value, hobj, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at hs
  have hn : (bound : ℝ) < 0 := by exact_mod_cast hnegative
  exact (not_lt_of_ge hs) hn

end AffineDual
end JSP000299.Certificates
