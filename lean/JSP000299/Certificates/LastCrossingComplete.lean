import JSP000299.Certificates.LastCrossingAssembly
import JSP000299.Certificates.CentralFourComplete
import JSP000299.Certificates.SixPhaseGridComplete

namespace JSP000299.Certificates

/-- Sharp upper bound at the last crossing of the JSP-000299 envelope,
for actual deeply divisible targets. The start-to-finish scale and
semigroup transfer are part of this statement. -/
theorem lastCrossingUpper :
    ∀ F : ℝ→ℝ, JSP000299.DeepSemigroupProfile F → F (37/84)≤3/28 :=
  lastCrossing_of_remaining central_four_of_actual FiveSeven.six_exception_of_actual

#print axioms lastCrossingUpper

end JSP000299.Certificates
