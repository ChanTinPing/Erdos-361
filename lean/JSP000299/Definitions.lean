import Erdos361.Statement
import Mathlib.Order.LiminfLimsup

open Filter Topology

namespace JSP000299

/-- The original maximum uses distinct-element subsets of `[1, M]`. -/
noncomputable abbrev extremum (M n : ℕ) : ℕ := Erdos361.Statement.F M n

/-- Normalized original maximum; `c*n` is floored inside `Erdos361.Fc`. -/
noncomputable def density (c : ℝ) (n : ℕ) : ℝ :=
  (Erdos361.Statement.Fc c n : ℝ) / (n : ℝ)

/-- Candidate lower-limit formula on the lower half of the cap range. -/
noncomputable def lowerHalf (c : ℝ) : ℝ :=
  if c ≤ 1 / 4 then
    let m : ℝ := (⌈(1 : ℝ) / c⌉₊ : ℕ)
    max (1 / (m * (m + 1))) (c - 1 / m)
  else if c ≤ 79 / 280 then 1 / 20
  else if c ≤ 2 / 7 then c - 13 / 56
  else if c ≤ 921 / 3080 then 3 / 56
  else if c ≤ 3 / 10 then c - 27 / 110
  else if c ≤ 67 / 220 then 3 / 55
  else if c ≤ 1 / 3 then c - 1 / 4
  else if c ≤ 23 / 60 then 1 / 12
  else if c ≤ 2 / 5 then c - 3 / 10
  else if c ≤ 59 / 140 then 1 / 10
  else if c ≤ 3 / 7 then c - 9 / 28
  else if c ≤ 37 / 84 then 3 / 28
  else c - 1 / 3

/-- The exact lower-limit candidate on all positive real caps. -/
noncomputable def benchmark (c : ℝ) : ℝ :=
  if 1 ≤ c then c - 1 / 2
  else if c ≤ 1 / 2 then lowerHalf c
  else lowerHalf (1 - c) + c - 1 / 2

/-- Formalization target for every positive real cap, stated without postulating a proof. -/
def ExactLiminf : Prop :=
  ∀ c : ℝ, 0 < c → Filter.liminf (density c) atTop = benchmark c

/-- The indices go to infinity and every fixed positive modulus eventually divides them. -/
def DeeplyDivisible (u : ℕ → ℕ) : Prop :=
  Tendsto u atTop atTop ∧ ∀ d : ℕ, 0 < d → ∀ᶠ j in atTop, d ∣ u j

/-- Auxiliary theorem target: the extremal densities converge along all deeply divisible sequences. -/
def DeepExact : Prop :=
  ∀ (c : ℝ) (u : ℕ → ℕ), 0 < c → DeeplyDivisible u →
    Tendsto (fun j => density c (u j)) atTop (𝓝 (benchmark c))

end JSP000299
