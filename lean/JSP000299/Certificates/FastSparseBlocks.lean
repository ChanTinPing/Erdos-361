import JSP000299.Certificates.FastSparseCancellation

open scoped BigOperators

namespace JSP000299.Certificates

namespace SparseTerms
theorem addTerms_append {n : ℕ} (v : Vector ℚ n) (s t : SparseTerms n) :
    addTerms v (s++t)=addTerms (addTerms v s) t := by simp only [addTerms,List.foldl_append]
end SparseTerms

namespace SparseDual

variable {m n : ℕ}

def blockTerms (d : SparseDual m n) (idx : List (Fin m)) : SparseTerms n :=
  idx.flatMap (fun j => SparseTerms.scale (d.weight j) (d.rows j))

def blockRhs (d : SparseDual m n) (idx : List (Fin m)) : ℚ :=
  (idx.map (fun j => d.weight j * d.rhs j)).sum

theorem block_terms_accum {d : SparseDual m n} (parts : List (List (Fin m))) (v : Vector ℚ n) :
    parts.foldl (fun a idx => SparseTerms.addTerms a (d.blockTerms idx)) v =
      SparseTerms.addTerms v (d.blockTerms parts.flatten) := by
  induction parts generalizing v with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldl_cons,List.flatten_cons,blockTerms,List.flatMap_append,
      SparseTerms.addTerms_append]
    exact ih _

theorem block_rhs_accum {d : SparseDual m n} (parts : List (List (Fin m))) :
    (parts.map d.blockRhs).sum=d.blockRhs parts.flatten := by
  induction parts with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,ih,blockRhs,List.map_append,List.sum_append]

theorem verify_blocks (d : SparseDual m n) (b : ℚ) (parts : List (List (Fin m)))
    (hw : ∀ j, 0≤d.weight j)
    (hp : parts.flatten=List.finRange m)
    (hc : parts.foldl (fun a idx => SparseTerms.addTerms a (d.blockTerms idx)) (Vector.replicate n 0) =
      Vector.ofFn d.objective)
    (hr : (parts.map d.blockRhs).sum ≤ b) : d.asAffine.Verified b := by
  apply d.verify_cancels b hw
  · rw [block_terms_accum,hp] at hc
    exact hc
  · rw [block_rhs_accum,hp] at hr
    unfold blockRhs at hr
    rw [← List.ofFn_eq_map,List.sum_ofFn] at hr
    exact hr

end SparseDual
end JSP000299.Certificates
