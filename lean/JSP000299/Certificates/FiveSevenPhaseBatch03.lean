import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase016 : PhysicalPhaseCertificate 5 35 8 where
  rows := ![.mono 7 8, .sublevel [32, 32, 32, 32] 1, .window [1, 1, 32, 32], .window [24, 24, 24, 24, 32, 32, 32], .window [0, 7, 16]]
  weight := ![1, (1 / 20), (1 / 40), (1 / 4), 1]
  measured := [0, 8, 16, 24, 32]
  low := (7 / 9)
  high := (1009 / 1296)

theorem alignedPhase016_verified : alignedPhase016.Verified ((17153 / 17280) : ℚ) := by
  decide +kernel

theorem alignedPhase016_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((7 / 9) : ℚ) : ℝ)≤β) (hr : β≤(((1009 / 1296) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase016_verified hl hr p).trans (show (((17153 / 17280) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase016, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase017 : PhysicalPhaseCertificate 8 35 8 where
  rows := ![.mono 7 8, .mono 23 24, .mono 31 32, .window [0, 0, 23], .sublevel [31, 32, 32] 10, .window [8, 10, 16, 32], .window [24, 24, 24, 24, 32, 32, 32], .window [0, 7, 16]]
  weight := ![(27 / 29), (1 / 29), (2 / 29), (1 / 29), (2 / 29), (2 / 29), (7 / 29), (27 / 29)]
  measured := [0, 8, 16, 24, 32]
  low := (1009 / 1296)
  high := (505 / 648)

theorem alignedPhase017_verified : alignedPhase017.Verified ((18685 / 18792) : ℚ) := by
  decide +kernel

theorem alignedPhase017_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1009 / 1296) : ℚ) : ℝ)≤β) (hr : β≤(((505 / 648) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase017_verified hl hr p).trans (show (((18685 / 18792) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase017, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase018 : PhysicalPhaseCertificate 13 35 8 where
  rows := ![.mono 0 1, .mono 7 8, .mono 15 16, .mono 23 24, .phase 0 1 5 (by decide), .window [0, 0, 23], .window [0, 15, 25, 25], .window [8, 9, 24, 24], .window [24, 24, 24, 24, 32, 32, 32], .window [16, 16, 16, 17], .window [16, 16, 32, 32, 32, 32, 32], .window [7, 8, 8], .window [8, 8, 16, 33]]
  weight := ![(10 / 79), (13 / 79), (5 / 79), (37 / 79), (10 / 79), (37 / 79), (5 / 79), (10 / 79), (3 / 79), (10 / 79), (12 / 79), (13 / 79), (10 / 79)]
  measured := [0, 8, 16, 24, 32]
  low := (505 / 648)
  high := (337 / 432)

theorem alignedPhase018_verified : alignedPhase018.Verified ((5055 / 5056) : ℚ) := by
  decide +kernel

theorem alignedPhase018_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((505 / 648) : ℚ) : ℝ)≤β) (hr : β≤(((337 / 432) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase018_verified hl hr p).trans (show (((5055 / 5056) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase018, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase019 : PhysicalPhaseCertificate 13 35 8 where
  rows := ![.mono 7 8, .mono 23 24, .phase 0 1 5 (by decide), .sublevel [24, 25] 6, .window [0, 0, 23], .window [1, 16, 16, 32], .window [8, 9, 24, 24], .window [6, 24, 24, 32, 32, 32], .window [7, 8, 8], .window [8, 8, 16, 33], .sublevel [32, 32, 32, 32] 1, .window [0, 7, 16], .window [16, 16, 16, 17]]
  weight := ![(4 / 15), (2 / 5), (1 / 10), (1 / 10), (2 / 5), (1 / 5), (1 / 10), (1 / 10), (1 / 6), (1 / 10), (1 / 10), (1 / 10), (1 / 10)]
  measured := [0, 8, 16, 24, 32]
  low := (337 / 432)
  high := (253 / 324)

theorem alignedPhase019_verified : alignedPhase019.Verified ((77671 / 77760) : ℚ) := by
  decide +kernel

theorem alignedPhase019_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((337 / 432) : ℚ) : ℝ)≤β) (hr : β≤(((253 / 324) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase019_verified hl hr p).trans (show (((77671 / 77760) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase019, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase020 : PhysicalPhaseCertificate 13 35 8 where
  rows := ![.mono 7 8, .mono 23 24, .endpointLow 33 0 11, .phase 0 1 5 (by decide), .sublevel [16, 32] 5, .window [16, 16, 16, 17], .window [16, 16, 32, 32, 32, 32, 32], .window [0, 0, 23], .window [5, 9, 9], .window [7, 8, 8], .window [24, 24, 24, 24, 32, 32, 32], .window [1, 16, 16, 32], .window [8, 16, 16, 25]]
  weight := ![(41 / 153), (23 / 51), (5 / 51), (5 / 51), (5 / 102), (5 / 51), (1 / 12), (23 / 51), (5 / 102), (41 / 153), (23 / 204), (5 / 51), (5 / 51)]
  measured := [0, 8, 16, 24, 32]
  low := (253 / 324)
  high := (1013 / 1296)

theorem alignedPhase020_verified : alignedPhase020.Verified ((17441725 / 17449344) : ℚ) := by
  decide +kernel

theorem alignedPhase020_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((253 / 324) : ℚ) : ℝ)≤β) (hr : β≤(((1013 / 1296) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase020_verified hl hr p).trans (show (((17441725 / 17449344) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase020, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase021 : PhysicalPhaseCertificate 7 35 8 where
  rows := ![.mono 7 8, .mono 23 24, .window [0, 0, 23], .window [24, 24, 24, 24, 32, 32, 32], .window [7, 8, 8], .window [16, 16, 32, 32, 32, 32, 32], .window [0, 7, 16]]
  weight := ![(47 / 51), (1 / 17), (1 / 17), (4 / 17), (2 / 51), (1 / 17), (15 / 17)]
  measured := [0, 8, 16, 24, 32]
  low := (1013 / 1296)
  high := (169 / 216)

theorem alignedPhase021_verified : alignedPhase021.Verified ((10985 / 11016) : ℚ) := by
  decide +kernel

theorem alignedPhase021_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1013 / 1296) : ℚ) : ℝ)≤β) (hr : β≤(((169 / 216) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase021_verified hl hr p).trans (show (((10985 / 11016) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase021, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase022 : PhysicalPhaseCertificate 8 34 8 where
  rows := ![.mono 7 8, .mono 23 24, .mono 31 32, .sublevel [20, 32] 9, .window [0, 7, 16], .sublevel [31, 32] 20, .window [23, 24, 24, 24, 32, 32, 32], .window [9, 32, 32, 32, 32, 32, 32, 32]]
  weight := ![1, (1 / 4), (1 / 40), (1 / 40), 1, (1 / 40), (1 / 4), (1 / 40)]
  measured := [0, 8, 16, 24, 32]
  low := (169 / 216)
  high := (1015 / 1296)

theorem alignedPhase022_verified : alignedPhase022.Verified ((3451 / 3456) : ℚ) := by
  decide +kernel

theorem alignedPhase022_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((169 / 216) : ℚ) : ℝ)≤β) (hr : β≤(((1015 / 1296) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase022_verified hl hr p).trans (show (((3451 / 3456) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase022, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase023 : PhysicalPhaseCertificate 10 34 8 where
  rows := ![.mono 5 6, .mono 7 8, .mono 9 10, .mono 10 11, .mono 11 12, .sublevel [24, 24] 6, .window [0, 7, 16], .sublevel [32, 32, 32] 12, .window [5, 24, 24, 32, 32, 32], .window [9, 32, 32, 32, 32, 32, 32, 32]]
  weight := ![(1 / 4), 1, (1 / 40), (1 / 40), (1 / 40), (1 / 4), 1, (1 / 40), (1 / 4), (1 / 40)]
  measured := [0, 8, 16, 24, 32]
  low := (1015 / 1296)
  high := (127 / 162)

theorem alignedPhase023_verified : alignedPhase023.Verified ((2159 / 2160) : ℚ) := by
  decide +kernel

theorem alignedPhase023_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1015 / 1296) : ℚ) : ℝ)≤β) (hr : β≤(((127 / 162) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase023_verified hl hr p).trans (show (((2159 / 2160) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase023, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
