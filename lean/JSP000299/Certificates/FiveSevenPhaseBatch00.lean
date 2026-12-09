import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase000 : PhysicalPhaseCertificate 20 37 8 where
  rows := ![.mono 6 7, .mono 7 8, .mono 9 10, .mono 11 12, .mono 12 13, .mono 13 14, .mono 14 15, .mono 15 16, .mono 18 19, .mono 19 20, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .window [19, 24, 24, 24, 24], .window [0, 9, 16], .sublevel [24, 32] 10, .window [0, 7, 18], .sublevel [32, 32] 18, .window [6, 8, 11]]
  weight := ![(1 / 3), (2 / 3), (2 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 6), (1 / 5), (1 / 5), (1 / 5), (1 / 5), (1 / 5), (1 / 30), (2 / 3), (2 / 3), (1 / 3), (1 / 6), (1 / 3)]
  measured := [0, 8, 16, 24, 32]
  low := (46 / 63)
  high := (983 / 1344)

theorem alignedPhase000_verified : alignedPhase000.Verified ((40303 / 40320) : ℚ) := by
  decide +kernel

theorem alignedPhase000_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((46 / 63) : ℚ) : ℝ)≤β) (hr : β≤(((983 / 1344) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase000_verified hl hr p).trans (show (((40303 / 40320) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase000, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase001 : PhysicalPhaseCertificate 18 37 8 where
  rows := ![.mono 1 2, .mono 6 7, .mono 7 8, .mono 16 17, .mono 19 20, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 24 25, .mono 32 33, .phase 0 1 5 (by decide), .sublevel [23, 24] 2, .window [0, 6, 19], .sublevel [32, 32] 19, .window [0, 9, 16], .window [6, 16, 16, 32], .window [0, 1, 24]]
  weight := ![(7 / 29), (26 / 29), (26 / 29), (3 / 29), (5 / 29), (5 / 29), (5 / 29), (5 / 29), (12 / 29), (3 / 29), (3 / 29), (3 / 29), (7 / 29), (13 / 29), (8 / 29), (3 / 29), (13 / 29), (10 / 29)]
  measured := [0, 8, 16, 24, 32]
  low := (983 / 1344)
  high := (211 / 288)

theorem alignedPhase001_verified : alignedPhase001.Verified ((7385 / 7424) : ℚ) := by
  decide +kernel

theorem alignedPhase001_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((983 / 1344) : ℚ) : ℝ)≤β) (hr : β≤(((211 / 288) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase001_verified hl hr p).trans (show (((7385 / 7424) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase001, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase002 : PhysicalPhaseCertificate 13 37 8 where
  rows := ![.mono 0 1, .mono 5 6, .mono 6 7, .mono 7 8, .mono 9 10, .mono 23 24, .mono 24 25, .phase 0 1 5 (by decide), .window [0, 9, 16], .window [7, 8, 10], .window [5, 8, 24, 33], .sublevel [23, 32] 10, .window [0, 8, 17]]
  weight := ![(1 / 6), (1 / 6), (1 / 6), (1 / 3), (2 / 3), (5 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6)]
  measured := [0, 8, 16, 24, 32]
  low := (211 / 288)
  high := (2959 / 4032)

theorem alignedPhase002_verified : alignedPhase002.Verified ((192335 / 193536) : ℚ) := by
  decide +kernel

theorem alignedPhase002_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((211 / 288) : ℚ) : ℝ)≤β) (hr : β≤(((2959 / 4032) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase002_verified hl hr p).trans (show (((192335 / 193536) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase002, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase003 : PhysicalPhaseCertificate 16 37 8 where
  rows := ![.mono 0 1, .mono 5 6, .mono 6 7, .mono 7 8, .mono 9 10, .mono 23 24, .mono 29 30, .mono 30 31, .mono 31 32, .phase 0 1 5 (by decide), .sublevel [25, 29] 9, .window [0, 9, 16], .window [7, 8, 10], .window [5, 8, 24, 33], .sublevel [23, 32] 10, .window [0, 8, 17]]
  weight := ![(1 / 6), (1 / 6), (1 / 6), (1 / 3), (1 / 2), (2 / 3), (1 / 6), (1 / 6), (1 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6), (1 / 6), (2 / 3), (1 / 6)]
  measured := [0, 8, 16, 24, 32]
  low := (2959 / 4032)
  high := (247 / 336)

theorem alignedPhase003_verified : alignedPhase003.Verified ((16055 / 16128) : ℚ) := by
  decide +kernel

theorem alignedPhase003_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((2959 / 4032) : ℚ) : ℝ)≤β) (hr : β≤(((247 / 336) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase003_verified hl hr p).trans (show (((16055 / 16128) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase003, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase004 : PhysicalPhaseCertificate 16 37 8 where
  rows := ![.mono 0 1, .mono 6 7, .mono 7 8, .mono 9 10, .mono 17 18, .mono 18 19, .mono 23 24, .phase 0 1 5 (by decide), .window [23, 23, 23, 23, 23], .sublevel [32, 32] 19, .window [0, 9, 16], .window [6, 16, 16, 32], .sublevel [23, 32] 10, .window [0, 0, 25], .window [0, 8, 17], .window [8, 8, 33, 33, 33]]
  weight := ![(3 / 17), (5 / 17), (5 / 17), (1 / 17), (4 / 17), (4 / 17), (14 / 17), (3 / 17), (13 / 85), (4 / 17), (4 / 17), (5 / 17), (1 / 17), (3 / 17), (7 / 17), (1 / 17)]
  measured := [0, 8, 16, 24, 32]
  low := (247 / 336)
  high := (2969 / 4032)

theorem alignedPhase004_verified : alignedPhase004.Verified ((2728511 / 2741760) : ℚ) := by
  decide +kernel

theorem alignedPhase004_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((247 / 336) : ℚ) : ℝ)≤β) (hr : β≤(((2969 / 4032) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase004_verified hl hr p).trans (show (((2728511 / 2741760) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase004, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase005 : PhysicalPhaseCertificate 13 37 8 where
  rows := ![.mono 0 1, .mono 5 6, .mono 6 7, .mono 7 8, .mono 9 10, .mono 10 11, .mono 24 25, .phase 0 1 5 (by decide), .window [0, 9, 16], .window [7, 8, 10], .window [5, 8, 24, 33], .sublevel [24, 32] 11, .window [0, 8, 17]]
  weight := ![(1 / 6), (1 / 6), (1 / 6), (1 / 3), (2 / 3), (5 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6)]
  measured := [0, 8, 16, 24, 32]
  low := (2969 / 4032)
  high := (1487 / 2016)

theorem alignedPhase005_verified : alignedPhase005.Verified ((96655 / 96768) : ℚ) := by
  decide +kernel

theorem alignedPhase005_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((2969 / 4032) : ℚ) : ℝ)≤β) (hr : β≤(((1487 / 2016) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase005_verified hl hr p).trans (show (((96655 / 96768) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase005, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
