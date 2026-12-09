import JSP000299.Definitions
import JSP000299.Upstream.LargeCap

open Filter Topology

namespace JSP000299

/-- The known non-oscillating range uses the upstream finite complementary-pair
solution and its limit. Our benchmark agrees with it including c = 1. -/
theorem density_tendsto_benchmark_cge_one (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (density c) atTop (𝓝 (benchmark c)) := by
  rw [benchmark, if_pos hc]
  exact UpstreamLargeCap.Fc_limit_cge1 c hc

theorem liminf_density_eq_benchmark_cge_one (c : ℝ) (hc : 1 ≤ c) :
    Filter.liminf (density c) atTop = benchmark c :=
  (density_tendsto_benchmark_cge_one c hc).liminf_eq

end JSP000299
