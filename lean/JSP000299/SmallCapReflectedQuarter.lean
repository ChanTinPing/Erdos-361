import JSP000299.SmallCapQuarter
import JSP000299.OriginalCapReflection

open Filter Topology
namespace JSP000299

/-- The exact upper-quarter range of the original distinct-subset
liminf, transferred from the analytic lower quarter. -/
theorem liminf_density_from_three_quarters {c : ℝ} (hc : 3/4 ≤ c) (h1 : c < 1) :
    Filter.liminf (density c) atTop = benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2 ≤ c by linarith) h1,
    liminf_density_to_one_quarter (show 0 < 1-c by linarith) (show 1-c ≤ 1/4 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1 ≤ 1-c by linarith),if_pos (show 1-c ≤ 1/2 by linarith),
    if_neg (show ¬1 ≤ c by linarith),if_neg (show ¬c ≤ 1/2 by linarith)]
  ring

end JSP000299
