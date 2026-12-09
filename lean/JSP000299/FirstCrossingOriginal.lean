import JSP000299.FirstCrossingOdd
import JSP000299.CrossingProfileScale
import JSP000299.SmallCapBandLower
import JSP000299.OriginalCapReflection

open Filter Topology
namespace JSP000299

theorem firstCrossing_profileUpper :
    ∀ F : ℝ → ℝ, DeepSemigroupProfile F → F (79/280) ≤ 1/20 := by
  have H := deep_profile_upper_at_unitCrossCutoff (1/20) firstCrossC (by norm_num) (by
    intro S scale F p n a A hn hd ha hN hA
    norm_num at hN
    exact firstCrossing_realized_upper_from_odd p n a hn hd ha hN hA firstCrossing_oddResidual)
  norm_num [firstCrossC] at H
  exact H

/-- The exact original distinct-subset lower limit at the first
nonreciprocal crossing, with all genuine semigroup layers discharged. -/
theorem liminf_density_first_crossing :
    Filter.liminf (density (79/280)) atTop=1/20 := by
  apply liminf_density_eq_of_profile_upper_and_lower (by norm_num) (by norm_num)
  · exact firstCrossing_profileUpper
  · intro ε hε
    have H := eventually_density_lower_by_open_band 4 (by decide) (79/280) ε hε
    norm_num [min_def] at H ⊢
    exact H

/-- The corresponding upper-half nonreciprocal crossing. -/
theorem liminf_density_first_crossing_reflected :
    Filter.liminf (density (201/280)) atTop=15/56 := by
  rw [liminf_density_reflect_cap (by norm_num) (by norm_num),
    show (1:ℝ)-201/280=79/280 by norm_num,liminf_density_first_crossing]
  norm_num

end JSP000299
