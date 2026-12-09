import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase012 : PhysicalPhaseCertificate 19 37 8 where
  rows := ![.mono 1 2, .mono 2 3, .mono 9 10, .mono 13 14, .mono 14 15, .mono 15 16, .mono 18 19, .mono 31 32, .phase 0 1 5 (by decide), .sublevel [24, 24] 3, .sublevel [24, 31] 10, .window [0, 7, 18], .sublevel [32, 32] 19, .window [0, 9, 16], .sublevel [32, 32, 32] 7, .window [13, 16, 32, 32, 32, 32], .window [0, 8, 17], .window [1, 8, 16], .window [3, 8, 25, 33]]
  weight := ![(1 / 21), (1 / 21), (4 / 21), (1 / 42), (1 / 42), (1 / 42), (2 / 21), (4 / 21), (5 / 21), (2 / 7), (4 / 21), (2 / 21), (2 / 21), (3 / 7), (2 / 21), (1 / 42), (5 / 21), (2 / 7), (5 / 21)]
  measured := [0, 8, 16, 24, 32]
  low := (751 / 1008)
  high := (1003 / 1344)

theorem alignedPhase012_verified : alignedPhase012.Verified ((25075 / 25088) : ℚ) := by
  decide +kernel

theorem alignedPhase012_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((751 / 1008) : ℚ) : ℝ)≤β) (hr : β≤(((1003 / 1344) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase012_verified hl hr p).trans (show (((25075 / 25088) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase012, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase013 : PhysicalPhaseCertificate 14 36 8 where
  rows := ![.mono 13 14, .mono 14 15, .mono 15 16, .phase 0 1 5 (by decide), .sublevel [14, 32] 1, .sublevel [15, 32] 2, .window [0, 9, 16], .window [13, 16, 32, 32, 32, 32], .window [1, 8, 16], .window [2, 17, 17, 33], .window [17, 24, 24, 24, 24], .window [0, 0, 25], .window [8, 8, 9], .window [8, 8, 32, 32, 33]]
  weight := ![(16 / 283), (31 / 283), (40 / 283), (71 / 283), (15 / 283), (9 / 283), (70 / 283), (16 / 283), (86 / 283), (9 / 283), (53 / 283), (71 / 283), (1 / 283), (62 / 283)]
  measured := [0, 8, 16, 24, 32]
  low := (1003 / 1344)
  high := (1507 / 2016)

theorem alignedPhase013_verified : alignedPhase013.Verified ((504845 / 507136) : ℚ) := by
  decide +kernel

theorem alignedPhase013_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1003 / 1344) : ℚ) : ℝ)≤β) (hr : β≤(((1507 / 2016) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase013_verified hl hr p).trans (show (((504845 / 507136) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase013, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase014 : PhysicalPhaseCertificate 14 36 8 where
  rows := ![.phase 0 1 5 (by decide), .sublevel [24, 32] 12, .sublevel [16, 32] 4, .sublevel [32, 32] 20, .window [0, 9, 16], .window [13, 16, 32, 32, 32, 32], .sublevel [25, 32] 13, .window [8, 8, 12], .window [8, 12, 24, 25], .window [25, 25, 25, 25, 25, 32], .window [0, 1, 24], .sublevel [20, 33] 9, .window [0, 8, 17], .window [4, 16, 16, 33]]
  weight := ![(25 / 109), (118 / 327), (16 / 109), (9 / 109), (34 / 109), (2 / 109), (2 / 109), (59 / 327), (59 / 327), (2 / 327), (25 / 109), (9 / 109), (25 / 109), (16 / 109)]
  measured := [0, 8, 16, 24, 32]
  low := (1507 / 2016)
  high := (3019 / 4032)

theorem alignedPhase014_verified : alignedPhase014.Verified ((389451 / 390656) : ℚ) := by
  decide +kernel

theorem alignedPhase014_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1507 / 2016) : ℚ) : ℝ)≤β) (hr : β≤(((3019 / 4032) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase014_verified hl hr p).trans (show (((389451 / 390656) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase014, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase015 : PhysicalPhaseCertificate 13 36 8 where
  rows := ![.mono 0 1, .mono 7 8, .phase 0 1 5 (by decide), .sublevel [16, 32] 4, .window [0, 8, 17], .window [8, 32, 32, 32, 32, 32, 32], .window [0, 0, 25], .window [13, 33, 33, 33, 33, 33, 33, 33], .sublevel [24, 33] 13, .window [7, 9, 9], .window [8, 24, 24, 24, 32], .window [0, 9, 16], .window [4, 16, 16, 32]]
  weight := ![(8 / 25), (7 / 50), (8 / 25), (16 / 75), (8 / 25), (1 / 150), (8 / 25), (1 / 25), (1 / 25), (7 / 50), (16 / 75), (1 / 25), (16 / 75)]
  measured := [0, 8, 16, 24, 32]
  low := (3019 / 4032)
  high := (3 / 4)

theorem alignedPhase015_verified : alignedPhase015.Verified (1 : ℚ) := by
  decide +kernel

theorem alignedPhase015_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((3019 / 4032) : ℚ) : ℝ)≤β) (hr : β≤(((3 / 4) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase015_verified hl hr p).trans (show ((1 : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase015, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
