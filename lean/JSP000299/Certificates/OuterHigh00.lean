import JSP000299.Certificates.AffineDual

open scoped Matrix

namespace JSP000299.Certificates

/-- Authentic rational dual from outer 37/84 chamber High #0.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh00 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (3 / 2), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (14 / 9), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := 1
  high := (721 / 720)

theorem outerHigh00_verified : outerHigh00.Verified (229 / 234) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh00_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh00.Feasible β x) : outerHigh00.value x ≤ (229 / 234) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh00_verified h)

end JSP000299.Certificates
