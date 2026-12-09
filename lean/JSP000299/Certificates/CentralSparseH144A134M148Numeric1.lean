import JSP000299.Certificates.CentralSparseH144A134M148Numbers
namespace JSP000299.Certificates.CentralSparseH144A134M148
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
theorem step3 : SparseTerms.addTerms cv2 (cert.blockTerms part3) = cv3 := by
  decide +kernel
theorem rhs3 : cert.blockRhs part3 = (0) := by
  decide +kernel

theorem step4 : SparseTerms.addTerms cv3 (cert.blockTerms part4) = cv4 := by
  decide +kernel
theorem rhs4 : cert.blockRhs part4 = (0) := by
  decide +kernel

theorem step5 : SparseTerms.addTerms cv4 (cert.blockTerms part5) = cv5 := by
  decide +kernel
theorem rhs5 : cert.blockRhs part5 = (0) := by
  decide +kernel

end JSP000299.Certificates.CentralSparseH144A134M148
