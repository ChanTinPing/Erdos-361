import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase040 : PhysicalPhaseCertificate 17 147 24 where
  rows := ![.mono 0 1, .mono 1 2, .slope 26 27, .mono 49 50, .mono 50 51, .mono 74 75, .mono 98 99, .mono 122 123, .endpointLow 146 7 9, .phase 0 2 7 (by decide), .phase 2 1 6 (by decide), .sublevel [123, 123] 75, .window [0, 3, 98], .sublevel [123, 123, 123] 27, .window [51, 98, 98, 98, 98], .window [0, 27, 74], .sublevel [49, 122] 0]
  weight := ![(10 / 17), (10 / 17), (10 / 17), (29 / 34), (9 / 34), (15 / 34), (7 / 17), (9 / 34), 1, 1, (7 / 17), (1 / 34), (7 / 17), (1 / 34), (5 / 34), (35 / 34), (29 / 34)]
  measured := [0, 24, 48, 72, 96, 120, 144]
  low := (655 / 1134)
  high := (5251 / 9072)

theorem alignedPhase040_verified : alignedPhase040.Verified ((1387679 / 1388016) : ℚ) := by
  decide +kernel

theorem alignedPhase040_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((655 / 1134) : ℚ) : ℝ)≤β) (hr : β≤(((5251 / 9072) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 7,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase040_verified hl hr p).trans (show (((1387679 / 1388016) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase040, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase041 : PhysicalPhaseCertificate 59 147 24 where
  rows := ![.mono 0 1, .mono 1 2, .mono 3 4, .mono 24 25, .mono 27 28, .mono 47 48, .mono 48 49, .mono 49 50, .mono 52 53, .mono 53 54, .mono 54 55, .mono 55 56, .mono 56 57, .mono 57 58, .mono 58 59, .mono 59 60, .mono 60 61, .mono 61 62, .mono 62 63, .mono 63 64, .mono 64 65, .mono 65 66, .mono 66 67, .mono 67 68, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .mono 74 75, .mono 98 99, .mono 99 100, .mono 114 115, .mono 115 116, .mono 116 117, .mono 117 118, .mono 118 119, .mono 119 120, .mono 122 123, .endpointHigh 145 11 5, .endpointLow 146 4 12, .phase 0 1 7 (by decide), .phase 0 2 7 (by decide), .phase 2 1 6 (by decide), .phase 3 1 6 (by decide), .sublevel [73, 98] 0, .sublevel [76, 98] 3, .sublevel [114, 114] 57, .window [0, 3, 98], .window [0, 75, 98, 98], .sublevel [75, 96] 0, .sublevel [75, 97] 1, .window [0, 27, 74], .window [52, 74, 74, 74], .sublevel [49, 122] 0, .sublevel [124, 144] 97, .window [24, 26, 51], .sublevel [121, 122, 122] 24, .window [47, 51, 51, 122], .window [25, 51, 122, 122, 122]]
  weight := ![(1301 / 2104), (631 / 2104), (2 / 263), (36 / 263), (2 / 263), (111 / 1052), (103 / 1052), (631 / 2104), (3 / 263), (3 / 263), (3 / 263), (3 / 263), (3 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (619 / 2104), (565 / 1052), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (2 / 263), (557 / 1052), (327 / 2104), (1761 / 2104), (327 / 2104), (1761 / 2104), (565 / 1052), (2 / 263), (327 / 2104), (2 / 263), (1 / 263), (573 / 1052), (17 / 263), (2 / 263), (343 / 2104), (565 / 1052), (5 / 263), (94 / 263), (2 / 263), (631 / 2104), (327 / 2104), (111 / 1052), (39 / 2104)]
  measured := [0, 24, 48, 72, 96, 120, 144]
  low := (5251 / 9072)
  high := (877 / 1512)

theorem alignedPhase041_verified : alignedPhase041.Verified ((188102821 / 190874880) : ℚ) := by
  decide +kernel

theorem alignedPhase041_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((5251 / 9072) : ℚ) : ℝ)≤β) (hr : β≤(((877 / 1512) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 7,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase041_verified hl hr p).trans (show (((188102821 / 190874880) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase041, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
