import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase028 : PhysicalPhaseCertificate 19 102 24 where
  rows := ![.mono 0 1, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .phase 0 1 5 (by decide), .window [0, 0, 68], .sublevel [48, 96] 18, .window [48, 48, 48, 49], .window [23, 96, 96, 96, 96, 96, 96, 96], .window [18, 25, 25], .window [24, 25, 72, 72], .sublevel [97, 97] 68, .window [20, 24, 24], .sublevel [73, 73] 20]
  weight := ![(9 / 37), (19 / 259), (19 / 259), (19 / 259), (46 / 259), (14 / 37), (14 / 37), (14 / 37), (14 / 37), (9 / 37), (1 / 2), (1 / 37), (9 / 37), (27 / 259), (1 / 37), (7 / 37), (9 / 74), (101 / 518), (9 / 74)]
  measured := [0, 24, 48, 72, 96]
  low := (85 / 108)
  high := (1021 / 1296)

theorem alignedPhase028_verified : alignedPhase028.Verified ((2684209 / 2685312) : ℚ) := by
  decide +kernel

theorem alignedPhase028_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((85 / 108) : ℚ) : ℝ)≤β) (hr : β≤(((1021 / 1296) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase028_verified hl hr p).trans (show (((2684209 / 2685312) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase028, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase029 : PhysicalPhaseCertificate 21 102 24 where
  rows := ![.mono 0 1, .mono 1 2, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 25 26, .mono 46 47, .mono 47 48, .endpointHigh 97 1 10, .endpointLow 98 0 11, .phase 0 1 5 (by decide), .phase 0 2 5 (by decide), .window [0, 20, 48], .window [47, 48, 48, 50], .sublevel [73, 73] 20, .window [0, 1, 96, 96], .window [73, 74, 96, 96, 96, 96, 96, 96, 96], .window [24, 25, 72, 72], .sublevel [49, 97] 20, .window [46, 49, 49, 49]]
  weight := ![(1 / 12), (1 / 42), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 42), (2 / 21), (5 / 42), (2 / 7), (1 / 42), (13 / 42), (1 / 42), (1 / 2), (1 / 42), (1 / 7), (1 / 4), (1 / 42), (1 / 3), (1 / 42), (2 / 21)]
  measured := [0, 24, 48, 72, 96]
  low := (1021 / 1296)
  high := (511 / 648)

theorem alignedPhase029_verified : alignedPhase029.Verified ((1330501 / 1330560) : ℚ) := by
  decide +kernel

theorem alignedPhase029_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1021 / 1296) : ℚ) : ℝ)≤β) (hr : β≤(((511 / 648) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase029_verified hl hr p).trans (show (((1330501 / 1330560) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase029, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase030 : PhysicalPhaseCertificate 16 101 24 where
  rows := ![.mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .endpointHigh 97 1 10, .phase 0 1 5 (by decide), .sublevel [73, 73] 20, .window [0, 0, 68], .window [20, 24, 24], .window [23, 49, 49, 72], .window [25, 48, 48, 72], .window [0, 1, 96, 96]]
  weight := ![(1 / 18), (1 / 18), (1 / 18), (2 / 9), (1 / 6), (1 / 6), (1 / 6), (1 / 6), (1 / 3), (1 / 3), (1 / 6), (1 / 6), (2 / 9), (1 / 6), (1 / 3), (1 / 3)]
  measured := [0, 24, 48, 72, 96]
  low := (511 / 648)
  high := (341 / 432)

theorem alignedPhase030_verified : alignedPhase030.Verified ((58199 / 58320) : ℚ) := by
  decide +kernel

theorem alignedPhase030_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((511 / 648) : ℚ) : ℝ)≤β) (hr : β≤(((341 / 432) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase030_verified hl hr p).trans (show (((58199 / 58320) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase030, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase031 : PhysicalPhaseCertificate 27 101 24 where
  rows := ![.mono 18 19, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 47 48, .mono 67 68, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .endpointLow 98 0 11, .phase 0 1 5 (by decide), .phase 0 2 5 (by decide), .sublevel [72, 72] 19, .window [0, 19, 49], .sublevel [96, 96] 67, .window [26, 73, 73, 73, 73], .window [0, 1, 67], .window [0, 0, 96, 97], .sublevel [48, 96] 19, .sublevel [48, 97] 20, .window [2, 18, 48], .window [47, 48, 48, 50], .window [24, 25, 72, 72], .window [20, 24, 24], .window [23, 48, 48, 74]]
  weight := ![(7 / 117), (17 / 351), (17 / 351), (17 / 351), (38 / 351), (7 / 117), (2 / 39), (2 / 39), (2 / 39), (2 / 39), (2 / 39), (7 / 117), (28 / 117), (7 / 117), (10 / 117), (28 / 117), (22 / 117), (7 / 117), (28 / 117), (1 / 9), (25 / 117), (5 / 39), (7 / 117), (7 / 117), (28 / 117), (62 / 351), (7 / 117)]
  measured := [0, 24, 48, 72, 96]
  low := (341 / 432)
  high := (64 / 81)

theorem alignedPhase031_verified : alignedPhase031.Verified ((312436 / 312741) : ℚ) := by
  decide +kernel

theorem alignedPhase031_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((341 / 432) : ℚ) : ℝ)≤β) (hr : β≤(((64 / 81) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase031_verified hl hr p).trans (show (((312436 / 312741) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase031, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
