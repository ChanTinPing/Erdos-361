import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase032 : PhysicalPhaseCertificate 10 50 8 where
  rows := ![.mono 11 12, .mono 12 13, .mono 13 14, .mono 14 15, .mono 15 16, .mono 31 32, .window [0, 11, 24], .sublevel [31, 32] 5, .window [5, 8, 40, 40], .window [8, 8, 48, 48, 48, 48]]
  weight := ![1, 1, 1, 1, 1, (1 / 2), 1, (1 / 2), (1 / 2), (1 / 4)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (46 / 81)
  high := (1721 / 3024)

theorem alignedPhase032_verified : alignedPhase032.Verified ((1721 / 1728) : ℚ) := by
  decide +kernel

theorem alignedPhase032_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((46 / 81) : ℚ) : ℝ)≤β) (hr : β≤(((1721 / 3024) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase032_verified hl hr p).trans (show (((1721 / 1728) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase032, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase033 : PhysicalPhaseCertificate 35 50 8 where
  rows := ![.mono 3 4, .mono 4 5, .mono 5 6, .mono 6 7, .mono 7 8, .mono 13 14, .mono 14 15, .mono 15 16, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 38 39, .mono 39 40, .endpointHigh 49 7 9, .phase 0 1 7 (by decide), .phase 1 1 6 (by decide), .window [0, 2, 33], .sublevel [40, 40, 40] 4, .window [0, 26, 33, 33], .window [18, 33, 33, 33, 33], .window [0, 10, 25], .sublevel [42, 42] 26, .window [9, 9, 17], .window [16, 17, 17, 42], .window [3, 8, 24], .sublevel [24, 48, 48] 4, .window [20, 24, 24, 24], .window [1, 16, 18], .window [0, 28, 32, 32], .window [0, 1, 34], .window [13, 16, 16, 48], .sublevel [38, 48] 28, .window [0, 25, 26, 41], .window [0, 40, 41, 41, 48, 48, 48]]
  weight := ![(1301 / 2888), (907 / 2888), (907 / 2888), (907 / 2888), (907 / 2888), (235 / 1083), (235 / 1083), (235 / 1083), (7 / 96), (7 / 96), (7 / 96), (7 / 96), (138 / 361), (138 / 361), (85 / 361), (85 / 361), (29 / 361), (29 / 361), (13 / 114), (1 / 38), (2 / 361), (29 / 361), (15 / 722), (28 / 361), (14 / 361), (1301 / 2888), (97 / 4332), (7 / 96), (27 / 361), (138 / 361), (29 / 361), (235 / 1083), (138 / 361), (27 / 361), (29 / 722)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (1721 / 3024)
  high := (2587 / 4536)

theorem alignedPhase033_verified : alignedPhase033.Verified ((471001799 / 471598848) : ℚ) := by
  decide +kernel

theorem alignedPhase033_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1721 / 3024) : ℚ) : ℝ)≤β) (hr : β≤(((2587 / 4536) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase033_verified hl hr p).trans (show (((471001799 / 471598848) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase033, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase034 : PhysicalPhaseCertificate 25 50 8 where
  rows := ![.mono 11 12, .mono 12 13, .mono 13 14, .mono 14 15, .mono 15 16, .mono 20 21, .mono 21 22, .endpointHigh 49 6 10, .phase 0 1 7 (by decide), .phase 1 1 6 (by decide), .window [0, 2, 33], .window [0, 11, 24], .window [20, 24, 24, 24], .sublevel [32, 48] 22, .window [8, 9, 18], .sublevel [32, 48, 48] 12, .sublevel [41, 48, 48] 21, .window [32, 32, 32, 32, 32, 48], .window [8, 8, 34, 42], .window [1, 8, 26], .sublevel [40, 40, 48] 12, .window [16, 16, 20, 40], .window [8, 40, 40, 40, 40, 40], .window [0, 10, 25], .window [17, 17, 17, 41]]
  weight := ![(62 / 167), (323 / 1336), (323 / 1336), (323 / 1336), (323 / 1336), (873 / 2672), (593 / 2672), (105 / 334), (105 / 334), (105 / 668), (105 / 668), (62 / 167), (35 / 334), (593 / 2672), (105 / 668), (213 / 5344), (35 / 334), (453 / 5344), (105 / 668), (105 / 668), (479 / 5344), (593 / 2672), (19 / 334), (105 / 668), (35 / 668)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (2587 / 4536)
  high := (5185 / 9072)

theorem alignedPhase034_verified : alignedPhase034.Verified ((1001 / 1002) : ℚ) := by
  decide +kernel

theorem alignedPhase034_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((2587 / 4536) : ℚ) : ℝ)≤β) (hr : β≤(((5185 / 9072) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase034_verified hl hr p).trans (show (((1001 / 1002) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase034, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase035 : PhysicalPhaseCertificate 30 50 8 where
  rows := ![.mono 0 1, .mono 2 3, .mono 3 4, .mono 4 5, .mono 5 6, .mono 6 7, .mono 7 8, .mono 14 15, .mono 15 16, .mono 22 23, .mono 23 24, .mono 35 36, .mono 36 37, .mono 37 38, .mono 38 39, .mono 39 40, .endpointHigh 49 4 12, .phase 0 1 7 (by decide), .sublevel [33, 35] 10, .sublevel [35, 40] 17, .sublevel [40, 41] 23, .window [0, 1, 33], .sublevel [40, 41, 41] 6, .window [0, 9, 25], .window [0, 17, 17], .window [8, 10, 16], .window [14, 16, 32, 40, 48], .sublevel [24, 48] 14, .window [2, 8, 24], .window [22, 32, 32, 32, 32]]
  weight := ![(130 / 4523), (3695 / 9046), (3695 / 9046), (3695 / 9046), (3695 / 9046), (2397 / 9046), (2397 / 9046), (972 / 4523), (972 / 4523), (551 / 9046), (453 / 9046), (267 / 4523), (267 / 4523), (267 / 4523), (267 / 4523), (267 / 4523), (1347 / 4523), (1347 / 4523), (130 / 4523), (137 / 4523), (49 / 4523), (1217 / 4523), (649 / 4523), (1347 / 4523), (742 / 4523), (130 / 4523), (2074 / 4523), (1102 / 4523), (3695 / 9046), (551 / 9046)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (5185 / 9072)
  high := (433 / 756)

theorem alignedPhase035_verified : alignedPhase035.Verified ((4490 / 4523) : ℚ) := by
  decide +kernel

theorem alignedPhase035_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((5185 / 9072) : ℚ) : ℝ)≤β) (hr : β≤(((433 / 756) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase035_verified hl hr p).trans (show (((4490 / 4523) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase035, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
