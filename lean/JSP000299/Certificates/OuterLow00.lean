import JSP000299.Certificates.AffineDual

open scoped Matrix

namespace JSP000299.Certificates

/-- Authentic rational dual from outer 37/84 chamber Low #0.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow00 : AffineDual 5 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0]
  weight := ![1, (1 / 5), (1 / 5), 1, (1 / 5)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (37 / 45)
  high := (2411 / 2925)

theorem outerLow00_verified : outerLow00.Verified (4822 / 4875) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow00_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow00.Feasible β x) : outerLow00.value x ≤ (4822 / 4875) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow00_verified h)

end JSP000299.Certificates
