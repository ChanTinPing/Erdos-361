import JSP000299.Certificates.FastSparse

open scoped BigOperators

namespace JSP000299.Certificates.SparseDual

variable {m n : ℕ}

/-- When the supplied dual has no residual at all, certify one vector
equality instead of recomputing the whole sparse accumulation in every
column residual. The underlying soundness theorem is unchanged. -/
theorem verify_cancels (d : SparseDual m n) (b : ℚ)
    (hw : ∀ j, 0≤d.weight j)
    (hc : d.combinedCols=Vector.ofFn d.objective)
    (hr : d.asAffine.combinedRhs≤b) : d.asAffine.Verified b := by
  apply d.verify_fast b hw
  have hz : d.missingTotal=0 := by
    unfold missingTotal
    rw [hc]
    simp only [Vector.getElem_ofFn, Fin.eta, sub_self, max_self, Finset.sum_const_zero]
  simpa only [fastUpper,hz,zero_mul,add_zero] using hr

end JSP000299.Certificates.SparseDual
