import JSP000299.S8.Original
import JSP000299.CentralCrossingGlue
import JSP000299.Certificates.LastCrossingComplete

open Filter

namespace JSP000299

/-- The exact lower limit of the normalized maximum cardinality of a subset
of `[1, ⌊c n⌋]` with no distinct subset summing to `n`, for every real `c > 0`. -/
theorem exact_liminf : ExactLiminf :=
  exactLiminf_of_last_crossing
    (fun c hc h => liminf_density_to_three_sevenths (c := c) hc h)
    Certificates.lastCrossingUpper

/-- The original lower-limit theorem, written without its bundled predicate. -/
theorem liminf_density_eq_benchmark (c : ℝ) (hc : 0 < c) :
    Filter.liminf (density c) atTop = benchmark c :=
  exact_liminf c hc

/-- The same result stated directly in the upstream original extremum, with
the floor and normalization made explicit. -/
theorem original_extremum_liminf (c : ℝ) (hc : 0 < c) :
    Filter.liminf
      (fun n : ℕ => (Erdos361.Statement.F ⌊c * (n : ℝ)⌋₊ n : ℝ) / (n : ℝ))
      atTop = benchmark c :=
  liminf_density_eq_benchmark c hc

/-- The exact last lower-half crossing of the original extremum. -/
theorem liminf_density_last_crossing :
    Filter.liminf (density (37 / 84)) atTop = 3 / 28 := by
  simpa only [show benchmark (37 / 84) = 3 / 28 by norm_num [benchmark, lowerHalf]]
    using liminf_density_eq_benchmark (37 / 84) (by norm_num)

/-- The reflected last crossing, on the upper half of the original cap range. -/
theorem liminf_density_last_crossing_reflected :
    Filter.liminf (density (47 / 84)) atTop = 1 / 6 := by
  rw [liminf_density_reflect_cap (by norm_num : (1 : ℝ) / 2 ≤ 47 / 84)
      (by norm_num : (47 : ℝ) / 84 < 1),
    show (1 : ℝ) - 47 / 84 = 37 / 84 by norm_num,
    liminf_density_last_crossing]
  norm_num

end JSP000299
