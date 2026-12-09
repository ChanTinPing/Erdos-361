import JSP000299.Certificates.CentralSparseH144A134M148Numeric0
import JSP000299.Certificates.CentralSparseH144A134M148Numeric1
import JSP000299.Certificates.CentralSparseH144A134M148Numeric2
import JSP000299.Certificates.CentralSparseH144A134M148Numeric3
import JSP000299.Certificates.CentralSparseH144A134M148Numeric4
namespace JSP000299.Certificates.CentralSparseH144A134M148
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
private def parts : List (List (Fin 332)) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13]

theorem verified : cert.asAffine.Verified ((142477/142560) : ℚ) := by
  apply cert.verify_blocks ((142477/142560) : ℚ) parts
  · decide +kernel
  · decide +kernel
  · have hLast : cv13=Vector.ofFn cert.objective := by decide +kernel
    simpa only [parts,List.foldl_cons,List.foldl_nil,step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13] using hLast
  · simp only [parts, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rhs0, rhs1, rhs2, rhs3, rhs4, rhs5, rhs6, rhs7, rhs8, rhs9, rhs10, rhs11, rhs12, rhs13] <;> norm_num


end JSP000299.Certificates.CentralSparseH144A134M148
