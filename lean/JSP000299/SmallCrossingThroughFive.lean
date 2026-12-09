import JSP000299.SmallCrossingThroughSix
import JSP000299.FifthCrossingThree
import JSP000299.FifthCrossingParity

open Filter Topology
namespace JSP000299
open Certificates

/-- The exact original small-cap crossings: every integer m≥5,
including all exceptional physical windows at c=7/30. -/
theorem liminf_density_smallCrossCap (m : ℕ) (hm : 5 ≤ m) :
    Filter.liminf (density (smallCrossCap m)) atTop = benchmark (smallCrossCap m) := by
  by_cases h6 : 6 ≤ m
  · exact liminf_density_smallCrossCap_m6 m h6
  have he : m=5 := by omega
  subst m
  rw [benchmark_smallCrossCap 5 (by decide)]
  apply liminf_density_eq_of_profile_upper_and_lower (smallCrossCap_pos 5 (by decide))
    ((smallCrossCap_le_quarter 5 (by decide)).trans (by norm_num))
  · apply smallCrossing_profile_upper_from_realized 5 (by decide)
    intro S scale F p n a A hn hd ha hN hA
    norm_num at hN ⊢
    have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
    exact smallCrossing_realized_upper_five_from_physical p n a hn hd ha hN hA
      (smallCrossing5_threeLayers_physical p n a A hn hd hA (ha.mono (fun _ H => H.2.1)) hN hz)
      (smallCrossing5_twoLayers_physical p n a A hn hd hA ha hN hz)
  · exact eventually_density_lower_at_smallCrossCap 5 (by decide)

end JSP000299
