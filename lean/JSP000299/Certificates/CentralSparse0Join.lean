import JSP000299.Certificates.CentralSparse0Proof
import JSP000299.Certificates.CentralDenseAndSparseRaw

namespace JSP000299.Certificates.CentralSparse0

/-- Both exact descriptions of the first sparse profile use the same
mass width; the only growth row here is a specialization of the
uniform genuine-semigroup growth family. -/
noncomputable def ofSparseBox {F : ℝ→ℝ}
    (h : CentralSparseBox F (15/16) (271/288) (149/144) (299/288)) : PhysicalProfile F := by
  have hW : sparseBoxWidth (15/16) (271/288)=1/16 := by
    norm_num [sparseBoxWidth,max_def]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hW] using h.base
  · intro j r k₀ k hj hk s t hs hst hL hR
    exact h.gap j r k₀ k hj hk hs hst
      (by simpa only [sparseGapBound,hW] using hL)
      (by simpa only [sparseGapBound,hW] using hR)
  · exact h.small (371/288) (by norm_num)
  · have hh := h.growth 1 (t := (299:ℝ)/288) (u := (371:ℝ)/288)
      (L := (15:ℝ)/8) (U := (299:ℝ)/144) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using hh

theorem sparseBox_upper (F : ℝ→ℝ)
    (h : CentralSparseBox F (15/16) (271/288) (149/144) (299/288)) : F (37/9)≤1 :=
  (physical F (ofSparseBox h)).trans (by norm_num)

end JSP000299.Certificates.CentralSparse0
