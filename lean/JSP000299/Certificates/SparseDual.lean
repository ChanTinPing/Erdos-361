import JSP000299.Certificates.AffineDual

open scoped BigOperators

namespace JSP000299.Certificates

abbrev SparseTerms (n : ℕ) := List (Fin n × ℚ)

namespace SparseTerms

def coeff {n : ℕ} : SparseTerms n → Fin n → ℚ
  | [], _ => 0
  | (j, c) :: tail, i => (if j = i then c else 0) + coeff tail i

def value {n : ℕ} (x : Fin n → ℝ) : SparseTerms n → ℝ
  | [] => 0
  | (i, c) :: tail => (c : ℝ) * x i + value x tail

theorem dot_eq_value {n : ℕ} (x : Fin n → ℝ) (s : SparseTerms n) :
    (∑ i, (coeff s i : ℝ) * x i) = value x s := by
  induction s with
  | nil => simp [coeff, value]
  | cons p tail ih =>
    rcases p with ⟨j, c⟩
    simp only [coeff, Rat.cast_add, add_mul, Finset.sum_add_distrib, ih, value]
    congr 1
    have h (i : Fin n) :
        ((if j = i then c else 0 : ℚ) : ℝ) * x i =
          if i = j then (c : ℝ) * x j else 0 := by
      by_cases e : i = j
      · subst i
        simp
      · simp [e, Ne.symm e]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end SparseTerms

/-- The single-cap version of the affine certificate, with rows kept in the
sparse form emitted by the original proof's exact rational checker. Columns
omitted by a caller never enter a certificate. -/
structure SparseDual (m n : ℕ) where
  rows : Fin m → SparseTerms n
  rhs : Fin m → ℚ
  weight : Fin m → ℚ
  objective : Fin n → ℚ
  cap : ℚ

namespace SparseDual

variable {m n : ℕ}

def asAffine (d : SparseDual m n) : AffineDual m n where
  coeff j := d.rows j |>.coeff
  betaCoeff := fun _ => 0
  rhs := d.rhs
  weight := d.weight
  objective := d.objective
  low := d.cap
  high := d.cap

def Feasible (d : SparseDual m n) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ d.cap) ∧
    (∀ j, SparseTerms.value x (d.rows j) ≤ d.rhs j)

theorem affineFeasible {d : SparseDual m n} {x : Fin n → ℝ}
    (h : d.Feasible x) : d.asAffine.Feasible d.cap x := by
  refine ⟨le_rfl, le_rfl, h.1, h.2.1, ?_⟩
  intro j
  simpa [asAffine, SparseTerms.dot_eq_value] using h.2.2 j

theorem sound {d : SparseDual m n} {x : Fin n → ℝ} {bound : ℚ}
    (certificate : d.asAffine.Verified bound) (h : d.Feasible x) :
    d.asAffine.value x ≤ bound :=
  AffineDual.sound certificate (affineFeasible h)

/-- Its objective is exactly one designated prefix coordinate. -/
theorem soundAt {d : SparseDual m n} {x : Fin n → ℝ} {bound : ℚ} {i : Fin n}
    (hobj : ∀ j, d.objective j = if j = i then 1 else 0)
    (certificate : d.asAffine.Verified bound) (h : d.Feasible x) :
    x i ≤ bound := by
  have hs := sound certificate h
  have hv : d.asAffine.value x = x i := by
    unfold AffineDual.value
    change (∑ j, (d.objective j : ℝ) * x j) = x i
    rw [Finset.sum_eq_single i]
    · simp [hobj i]
    · intro j _ hj
      simp [hobj j, hj]
    · simp
  exact hv ▸ hs

theorem infeasible {d : SparseDual m n} {bound : ℚ}
    (certificate : d.asAffine.Verified bound) (hobj : ∀ i, d.objective i = 0)
    (hnegative : bound < 0) (x : Fin n → ℝ) :
    ¬ d.Feasible x := by
  intro h
  exact AffineDual.infeasible certificate hobj hnegative d.cap x (affineFeasible h)

end SparseDual
end JSP000299.Certificates
