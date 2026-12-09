import JSP000299.Certificates.SparseDual

open scoped BigOperators

namespace JSP000299.Certificates
namespace SparseTerms

variable {n : ℕ}
def addTerms (v : Vector ℚ n) (s : SparseTerms n) : Vector ℚ n :=
  s.foldl (fun acc (j, c) => acc.set j.val (acc[j.val] + c) j.isLt) v

theorem addTerms_get (v : Vector ℚ n) (s : SparseTerms n) (i : Fin n) :
    (addTerms v s)[i.val] = v[i.val] + coeff s i := by
  induction s generalizing v with
  | nil => simp [addTerms, coeff]
  | cons p tail ih =>
    rcases p with ⟨j, c⟩
    change (addTerms (v.set j.val (v[j.val] + c) j.isLt) tail)[i.val] =
      v[i.val] + coeff ((j,c)::tail) i
    rw [ih]
    by_cases e : j = i
    · subst j
      simp only [Vector.getElem_set_self, coeff, if_true]
      exact add_assoc _ _ _
    · have h : j.val ≠ i.val := fun he => e (Fin.ext he)
      simp [Vector.getElem_set_ne _ _ h, coeff, e]

theorem coeff_append (s t : SparseTerms n) (i : Fin n) :
    coeff (s ++ t) i = coeff s i + coeff t i := by
  induction s with
  | nil => simp [coeff]
  | cons p s ih =>
    rcases p with ⟨j, c⟩
    simp [coeff, ih, add_assoc]

def scale (w : ℚ) (s : SparseTerms n) : SparseTerms n :=
  s.map (fun (j,c) => (j,w*c))

theorem coeff_scale (w : ℚ) (s : SparseTerms n) (i : Fin n) :
    coeff (scale w s) i = w * coeff s i := by
  induction s with
  | nil => simp [scale, coeff]
  | cons p s ih =>
    rcases p with ⟨j, c⟩
    change ((if j = i then w*c else 0) + coeff (scale w s) i) =
      w * ((if j = i then c else 0) + coeff s i)
    by_cases e : j = i <;> simp [e, ih, mul_add]

end SparseTerms

namespace SparseDual

variable {m n : ℕ} (d : SparseDual m n)
private theorem coeff_flatMap {ι : Type*} (xs : List ι) (s : ι → SparseTerms n) (i : Fin n) :
    SparseTerms.coeff (xs.flatMap s) i = (xs.map (fun j => (s j).coeff i)).sum := by
  induction xs with
  | nil => simp [SparseTerms.coeff]
  | cons j xs ih => simp [SparseTerms.coeff_append, ih]

def combinedCols : Vector ℚ n :=
  SparseTerms.addTerms (Vector.replicate n 0) ((List.finRange m).flatMap
    (fun j => SparseTerms.scale (d.weight j) (d.rows j)))

theorem combinedCols_eq (i : Fin n) : d.combinedCols[i.val] = d.asAffine.column i := by
  rw [combinedCols, SparseTerms.addTerms_get, coeff_flatMap]
  simp only [SparseTerms.coeff_scale, Vector.getElem_replicate, zero_add]
  change (List.map (fun j => d.weight j * (d.rows j).coeff i) (List.finRange m)).sum =
    ∑ j : Fin m, d.weight j * (d.rows j).coeff i
  rw [← List.ofFn_eq_map, List.sum_ofFn]

def missingTotal : ℚ :=
  let v := d.combinedCols
  ∑ i : Fin n, max 0 (d.objective i - v[i.val])

def fastUpper : ℚ := d.asAffine.combinedRhs + d.missingTotal * d.cap

theorem fastUpper_eq : d.fastUpper = d.asAffine.upper := by
  unfold fastUpper AffineDual.upper AffineDual.residualSlope
  simp only [asAffine, AffineDual.combinedBeta, mul_zero, Finset.sum_const_zero, sub_zero,
    max_self]
  congr 2
  unfold missingTotal AffineDual.missing
  apply Finset.sum_congr rfl
  intro i _
  rw [combinedCols_eq, asAffine]

theorem verify_fast (b : ℚ) (hw : ∀ j, 0 ≤ d.weight j) (hu : d.fastUpper ≤ b) :
    d.asAffine.Verified b :=
  ⟨hw, d.fastUpper_eq ▸ hu⟩

end SparseDual
end JSP000299.Certificates
