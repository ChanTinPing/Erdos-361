import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase042 : PhysicalPhaseCertificate 39 146 24 where
  rows := ![.mono 0 1, .mono 3 4, .mono 4 5, .mono 25 26, .mono 26 27, .mono 28 29, .mono 48 49, .mono 51 52, .mono 74 75, .mono 111 112, .mono 112 113, .mono 113 114, .mono 114 115, .mono 115 116, .mono 116 117, .mono 117 118, .mono 118 119, .mono 119 120, .mono 120 121, .mono 123 124, .endpointHigh 145 11 5, .phase 0 1 7 (by decide), .phase 1 2 6 (by decide), .phase 1 3 6 (by decide), .phase 3 2 6 (by decide), .sublevel [74, 97] 0, .sublevel [77, 97] 3, .sublevel [101, 123] 53, .window [0, 4, 97], .sublevel [123, 123, 123] 28, .window [53, 97, 97, 97, 97], .window [0, 28, 73], .window [52, 73, 73, 73], .window [25, 25, 51], .window [111, 120, 120, 120, 120, 120, 120, 120], .sublevel [76, 100] 5, .window [3, 49, 49], .sublevel [99, 121, 121] 0, .window [48, 49, 49, 125]]
  weight := ![(512 / 875), (404 / 2625), (151 / 525), (334 / 2625), (334 / 2625), (4 / 875), (4 / 875), (601 / 2625), (334 / 2625), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (31 / 750), (124 / 375), (743 / 2625), 1, 1, (346 / 2625), (743 / 2625), (4 / 875), (334 / 2625), (4 / 875), (4 / 875), (1094 / 2625), (71 / 525), (8 / 875), (74 / 175), (142 / 2625), (187 / 525), (31 / 750), (743 / 2625), (2 / 7), (334 / 2625), (4 / 875)]
  measured := [0, 24, 48, 72, 96, 120, 144]
  low := (877 / 1512)
  high := (5273 / 9072)

theorem alignedPhase042_verified : alignedPhase042.Verified ((94311689 / 95256000) : ℚ) := by
  decide +kernel

theorem alignedPhase042_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((877 / 1512) : ℚ) : ℝ)≤β) (hr : β≤(((5273 / 9072) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 7,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase042_verified hl hr p).trans (show (((94311689 / 95256000) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase042, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase043 : PhysicalPhaseCertificate 20 49 8 where
  rows := ![.mono 37 38, .mono 38 39, .mono 39 40, .endpointHigh 48 11 5, .phase 0 1 6 (by decide), .phase 1 1 6 (by decide), .window [0, 2, 32], .window [0, 26, 32, 32], .window [0, 10, 24], .window [18, 24, 24, 24], .window [0, 17, 17], .window [16, 17, 17, 40], .window [1, 8, 25], .window [16, 16, 16, 42], .window [37, 40, 40, 40, 40, 40, 40, 40], .window [8, 8, 18], .window [8, 8, 33, 41], .window [9, 9, 16], .window [9, 9, 32, 40], .window [32, 34, 34, 40, 40, 40, 40]]
  weight := ![(131 / 3936), (131 / 3936), (131 / 3936), 1, (91 / 246), (22 / 123), (22 / 123), (22 / 123), (22 / 123), (37 / 246), (23 / 246), (1 / 492), (47 / 246), (22 / 123), (131 / 3936), (7 / 246), (47 / 246), (15 / 164), (1 / 246), (11 / 123)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (5273 / 9072)
  high := (1321 / 2268)

theorem alignedPhase043_verified : alignedPhase043.Verified ((178517341 / 178536960) : ℚ) := by
  decide +kernel

theorem alignedPhase043_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((5273 / 9072) : ℚ) : ℝ)≤β) (hr : β≤(((1321 / 2268) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase043_verified hl hr p).trans (show (((178517341 / 178536960) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase043, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase044 : PhysicalPhaseCertificate 25 49 8 where
  rows := ![.mono 3 4, .mono 4 5, .mono 5 6, .mono 6 7, .mono 7 8, .endpointHigh 48 11 5, .phase 0 1 6 (by decide), .phase 0 2 6 (by decide), .window [0, 1, 33], .window [0, 24, 33, 33], .window [15, 25, 25, 25], .window [8, 9, 17], .window [8, 9, 32, 41], .sublevel [26, 41] 10, .sublevel [32, 40] 15, .window [3, 7, 24], .window [18, 24, 24, 24], .sublevel [34, 41] 18, .window [2, 16, 32, 40], .sublevel [25, 42] 10, .window [1, 16, 17], .window [16, 16, 16, 42], .window [0, 10, 24], .window [0, 10, 40, 40], .window [0, 40, 40, 41, 41, 41]]
  weight := ![(13 / 2751), (13 / 2751), (13 / 2751), (13 / 2751), (26 / 2751), 1, (429 / 917), (151 / 2751), (551 / 2751), (368 / 2751), (142 / 917), (551 / 2751), (736 / 2751), (151 / 2751), (142 / 917), (13 / 2751), (302 / 2751), (151 / 2751), (151 / 2751), (3 / 917), (736 / 2751), (142 / 2751), (26 / 2751), (95 / 917), (83 / 2751)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (1321 / 2268)
  high := (1765 / 3024)

theorem alignedPhase044_verified : alignedPhase044.Verified ((634033 / 635040) : ℚ) := by
  decide +kernel

theorem alignedPhase044_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1321 / 2268) : ℚ) : ℝ)≤β) (hr : β≤(((1765 / 3024) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase044_verified hl hr p).trans (show (((634033 / 635040) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase044, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase045 : PhysicalPhaseCertificate 24 49 8 where
  rows := ![.mono 2 3, .mono 3 4, .mono 4 5, .mono 5 6, .mono 6 7, .mono 7 8, .mono 17 18, .mono 41 42, .span 48, .phase 0 1 6 (by decide), .phase 0 2 6 (by decide), .sublevel [33, 33] 9, .window [0, 2, 32], .window [0, 26, 32, 32], .window [18, 32, 32, 32, 32], .window [0, 10, 24], .window [18, 24, 24, 24], .window [16, 16, 17, 41], .sublevel [40, 42] 25, .window [9, 9, 16], .sublevel [25, 42] 10, .window [1, 8, 25], .window [8, 8, 34, 40], .window [33, 40, 40, 40, 40, 40, 40, 42]]
  weight := ![(32 / 517), (32 / 517), (32 / 517), (32 / 517), (32 / 517), (32 / 517), (14 / 517), (14 / 517), 1, (109 / 517), (89 / 517), (37 / 517), (11 / 47), (89 / 517), (5 / 517), (109 / 517), (70 / 517), (123 / 517), (20 / 517), (73 / 517), (20 / 517), (109 / 517), (89 / 517), (35 / 517)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (1765 / 3024)
  high := (379 / 648)

theorem alignedPhase045_verified : alignedPhase045.Verified ((12445787 / 12507264) : ℚ) := by
  decide +kernel

theorem alignedPhase045_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1765 / 3024) : ℚ) : ℝ)≤β) (hr : β≤(((379 / 648) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase045_verified hl hr p).trans (show (((12445787 / 12507264) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase045, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
