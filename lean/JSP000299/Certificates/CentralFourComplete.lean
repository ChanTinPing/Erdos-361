import JSP000299.Certificates.CentralOrdinaryLedger
import JSP000299.Certificates.CentralFourRealized
import JSP000299.Certificates.LastCrossingAssembly

namespace JSP000299.Certificates
open CentralTyped

theorem central_four_coverage : CentralBoxCoverage := by
  intro a m ha ha' hm hm' hp
  rcases certified_choice ha ha' hm hm' hp with hc|hf|hs
  · exact Or.inl (fun p => from_entry hc p)
  · exact Or.inr (Or.inl (fun p => from_entry hf p))
  · exact Or.inr (Or.inr hs)

theorem central_four_of_actual : LastCrossingBranch (fun A => 101/117≤A ∧ A<1) :=
  central_four_of_coverage central_four_coverage

#print axioms central_four_of_actual

end JSP000299.Certificates
