import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase024 : PhysicalPhaseCertificate 23 102 24 where
  rows := ![.mono 5 6, .mono 15 16, .mono 16 17, .mono 17 18, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 25 26, .mono 97 98, .phase 0 2 5 (by decide), .window [0, 18, 50], .sublevel [72, 74] 20, .window [5, 15, 48], .sublevel [48, 96] 18, .sublevel [96, 98] 68, .sublevel [96, 96, 96, 96] 6, .window [0, 0, 68], .window [2, 48, 72, 72], .window [18, 25, 25], .window [24, 25, 48, 97], .window [20, 24, 24], .window [24, 74, 74, 74, 74]]
  weight := ![(1 / 43), (1 / 43), (1 / 43), (1 / 43), (49 / 516), (49 / 516), (49 / 516), (49 / 516), (23 / 86), (3 / 86), (23 / 86), (23 / 86), (17 / 86), (1 / 43), (35 / 86), (10 / 43), (1 / 43), (10 / 43), (23 / 86), (5 / 43), (3 / 86), (151 / 516), (3 / 172)]
  measured := [0, 24, 48, 72, 96]
  low := (127 / 162)
  high := (113 / 144)

theorem alignedPhase024_verified : alignedPhase024.Verified ((148595 / 148608) : ℚ) := by
  decide +kernel

theorem alignedPhase024_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((127 / 162) : ℚ) : ℝ)≤β) (hr : β≤(((113 / 144) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase024_verified hl hr p).trans (show (((148595 / 148608) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase024, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase025 : PhysicalPhaseCertificate 23 102 24 where
  rows := ![.mono 0 1, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .endpointLow 98 0 11, .phase 0 1 5 (by decide), .phase 0 2 5 (by decide), .window [0, 18, 50], .sublevel [96, 96, 96, 96] 6, .sublevel [72, 74] 20, .window [0, 0, 68], .sublevel [72, 97] 43, .window [24, 26, 72, 72], .sublevel [48, 96] 18, .sublevel [96, 98] 68, .window [0, 20, 48], .window [48, 48, 49, 49], .window [43, 48, 96, 96, 96, 96, 96], .window [48, 73, 96, 96, 96, 96, 96, 96], .window [2, 24, 72, 96], .window [6, 24, 96, 96, 98], .window [25, 96, 96, 96, 96, 96, 96, 96]]
  weight := ![(2 / 189), (10 / 27), (10 / 27), (10 / 27), (10 / 27), (1 / 7), (2 / 189), (37 / 189), (37 / 189), (2 / 63), (37 / 189), (4 / 189), (2 / 189), (37 / 189), (37 / 189), (4 / 189), (107 / 189), (1 / 189), (2 / 189), (2 / 189), (37 / 189), (2 / 63), (2 / 189)]
  measured := [0, 24, 48, 72, 96]
  low := (113 / 144)
  high := (509 / 648)

theorem alignedPhase025_verified : alignedPhase025.Verified ((1153387 / 1154736) : ℚ) := by
  decide +kernel

theorem alignedPhase025_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((113 / 144) : ℚ) : ℝ)≤β) (hr : β≤(((509 / 648) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase025_verified hl hr p).trans (show (((1153387 / 1154736) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase025, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase026 : PhysicalPhaseCertificate 24 102 24 where
  rows := ![.mono 1 2, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 24 25, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .phase 0 1 5 (by decide), .phase 0 2 5 (by decide), .sublevel [49, 96] 19, .window [0, 0, 68], .window [20, 24, 24], .window [24, 24, 73, 73], .sublevel [48, 97] 19, .sublevel [72, 74] 20, .window [72, 72, 72, 96, 96, 96, 96, 96], .sublevel [48, 98] 20, .window [1, 19, 48], .window [48, 48, 48, 50], .window [26, 48, 48, 72], .window [48, 72, 96, 96, 96, 96, 96, 96]]
  weight := ![(25 / 298), (74 / 447), (74 / 447), (74 / 447), (74 / 447), (25 / 298), (62 / 149), (62 / 149), (62 / 149), (62 / 149), (25 / 298), (25 / 298), (25 / 298), (62 / 149), (1 / 3), (25 / 596), (25 / 298), (25 / 298), (17 / 298), (25 / 298), (25 / 149), (25 / 298), (25 / 298), (23 / 298)]
  measured := [0, 24, 48, 72, 96]
  low := (509 / 648)
  high := (1019 / 1296)

theorem alignedPhase026_verified : alignedPhase026.Verified ((9267805 / 9268992) : ℚ) := by
  decide +kernel

theorem alignedPhase026_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((509 / 648) : ℚ) : ℝ)≤β) (hr : β≤(((1019 / 1296) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase026_verified hl hr p).trans (show (((9267805 / 9268992) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase026, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase027 : PhysicalPhaseCertificate 20 102 24 where
  rows := ![.mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 68 69, .mono 69 70, .mono 70 71, .mono 71 72, .endpointLow 98 0 11, .phase 0 2 5 (by decide), .window [0, 18, 50], .window [0, 0, 68], .sublevel [72, 74] 20, .sublevel [72, 96] 42, .sublevel [48, 96] 18, .window [42, 48, 96, 96, 96, 96, 96], .sublevel [72, 72] 18, .window [20, 24, 24], .window [2, 18, 48], .window [26, 48, 48, 72]]
  weight := ![(83 / 474), (83 / 474), (83 / 474), (83 / 474), (27 / 79), (27 / 79), (27 / 79), (27 / 79), (25 / 158), (25 / 158), (25 / 158), (27 / 79), (25 / 158), (15 / 158), (43 / 158), (15 / 158), (7 / 158), (1 / 3), (25 / 158), (25 / 158)]
  measured := [0, 24, 48, 72, 96]
  low := (1019 / 1296)
  high := (85 / 108)

theorem alignedPhase027_verified : alignedPhase027.Verified ((750625 / 750816) : ℚ) := by
  decide +kernel

theorem alignedPhase027_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1019 / 1296) : ℚ) : ℝ)≤β) (hr : β≤(((85 / 108) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 24 z) :
    (∑ j∈Finset.range 5,z (24*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase027_verified hl hr p).trans (show (((750625 / 750816) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase027, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
