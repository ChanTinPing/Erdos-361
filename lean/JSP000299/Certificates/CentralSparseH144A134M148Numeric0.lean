import JSP000299.Certificates.CentralSparseH144A134M148Numbers
namespace JSP000299.Certificates.CentralSparseH144A134M148
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
theorem step0 : SparseTerms.addTerms (Vector.replicate 333 0) (cert.blockTerms part0) = cv0 := by
  decide +kernel
theorem rhs0 : cert.blockRhs part0 = (25/216) := by
  decide +kernel

theorem step1 : SparseTerms.addTerms cv0 (cert.blockTerms part1) = cv1 := by
  decide +kernel
theorem rhs1 : cert.blockRhs part1 = (5/72) := by
  decide +kernel

theorem step2 : SparseTerms.addTerms cv1 (cert.blockTerms part2) = cv2 := by
  decide +kernel
theorem rhs2 : cert.blockRhs part2 = (0) := by
  decide +kernel

end JSP000299.Certificates.CentralSparseH144A134M148
