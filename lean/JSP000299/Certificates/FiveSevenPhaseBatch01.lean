import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase006 : PhysicalPhaseCertificate 18 37 8 where
  rows := ![.mono 0 1, .mono 7 8, .mono 10 11, .mono 11 12, .mono 12 13, .mono 13 14, .mono 14 15, .mono 15 16, .mono 22 23, .mono 23 24, .phase 0 1 5 (by decide), .window [0, 9, 16], .window [7, 8, 10], .sublevel [33, 33, 33] 9, .sublevel [22, 32] 9, .sublevel [24, 32] 11, .window [0, 8, 17], .window [0, 0, 25]]
  weight := ![(3 / 38), (8 / 19), (8 / 19), (3 / 19), (3 / 19), (3 / 19), (3 / 19), (3 / 19), (25 / 38), (25 / 38), (3 / 38), (29 / 38), (8 / 19), (1 / 38), (25 / 38), (5 / 19), (3 / 38), (3 / 38)]
  measured := [0, 8, 16, 24, 32]
  low := (1487 / 2016)
  high := (331 / 448)

theorem alignedPhase006_verified : alignedPhase006.Verified ((136041 / 136192) : ℚ) := by
  decide +kernel

theorem alignedPhase006_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((1487 / 2016) : ℚ) : ℝ)≤β) (hr : β≤(((331 / 448) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase006_verified hl hr p).trans (show (((136041 / 136192) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase006, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase007 : PhysicalPhaseCertificate 16 37 8 where
  rows := ![.mono 5 6, .mono 6 7, .mono 7 8, .mono 31 32, .phase 0 1 5 (by decide), .window [0, 7, 18], .sublevel [16, 32] 3, .sublevel [31, 32] 18, .window [0, 9, 16], .window [5, 16, 16, 32], .window [11, 32, 32, 32, 32, 32, 32], .sublevel [24, 24] 3, .sublevel [24, 32] 11, .window [0, 1, 24], .window [0, 8, 17], .window [3, 8, 25, 33]]
  weight := ![(23 / 94), (23 / 94), (25 / 94), (1 / 47), (23 / 94), (1 / 47), (1 / 47), (1 / 47), (23 / 94), (23 / 94), (3 / 47), (21 / 94), (3 / 47), (23 / 94), (23 / 94), (23 / 94)]
  measured := [0, 8, 16, 24, 32]
  low := (331 / 448)
  high := (373 / 504)

theorem alignedPhase007_verified : alignedPhase007.Verified ((375611 / 379008) : ℚ) := by
  decide +kernel

theorem alignedPhase007_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((331 / 448) : ℚ) : ℝ)≤β) (hr : β≤(((373 / 504) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase007_verified hl hr p).trans (show (((375611 / 379008) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase007, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase008 : PhysicalPhaseCertificate 17 37 8 where
  rows := ![.mono 1 2, .mono 2 3, .mono 6 7, .mono 7 8, .mono 23 24, .phase 0 1 5 (by decide), .sublevel [24, 24] 3, .sublevel [24, 25] 4, .window [0, 9, 16], .window [6, 8, 11], .sublevel [24, 33, 33] 1, .sublevel [24, 32] 11, .window [0, 0, 25], .window [23, 32, 32, 32, 32, 32, 32, 32], .window [0, 8, 17], .window [1, 8, 16], .window [4, 16, 16, 33]]
  weight := ![(79 / 273), (79 / 273), (1 / 273), (1 / 273), (31 / 273), (55 / 273), (79 / 273), (1 / 273), (55 / 273), (1 / 273), (9 / 91), (1 / 273), (18 / 91), (31 / 273), (55 / 273), (23 / 39), (1 / 273)]
  measured := [0, 8, 16, 24, 32]
  low := (373 / 504)
  high := (427 / 576)

theorem alignedPhase008_verified : alignedPhase008.Verified ((59353 / 59904) : ℚ) := by
  decide +kernel

theorem alignedPhase008_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((373 / 504) : ℚ) : ℝ)≤β) (hr : β≤(((427 / 576) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase008_verified hl hr p).trans (show (((59353 / 59904) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase008, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase009 : PhysicalPhaseCertificate 17 37 8 where
  rows := ![.mono 1 2, .mono 2 3, .mono 9 10, .mono 17 18, .mono 18 19, .mono 22 23, .mono 23 24, .phase 0 1 5 (by decide), .sublevel [24, 24] 3, .sublevel [23, 32] 10, .window [22, 23, 23, 23, 23], .sublevel [32, 32] 19, .window [0, 9, 16], .window [0, 8, 17], .window [1, 8, 16], .sublevel [32, 33, 33] 9, .window [25, 25, 25, 25, 25, 33]]
  weight := ![(2 / 7), (2 / 7), (8 / 35), (2 / 7), (2 / 7), (2 / 175), (2 / 7), (1 / 7), (2 / 7), (8 / 35), (2 / 175), (2 / 7), (3 / 7), (3 / 7), (3 / 7), (2 / 35), (1 / 35)]
  measured := [0, 8, 16, 24, 32]
  low := (427 / 576)
  high := (499 / 672)

theorem alignedPhase009_verified : alignedPhase009.Verified ((312873 / 313600) : ℚ) := by
  decide +kernel

theorem alignedPhase009_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((427 / 576) : ℚ) : ℝ)≤β) (hr : β≤(((499 / 672) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase009_verified hl hr p).trans (show (((312873 / 313600) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase009, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase010 : PhysicalPhaseCertificate 18 37 8 where
  rows := ![.mono 7 8, .mono 10 11, .mono 13 14, .mono 14 15, .mono 15 16, .mono 22 23, .mono 23 24, .phase 0 1 5 (by decide), .sublevel [22, 24] 1, .window [0, 9, 16], .sublevel [24, 33, 33] 1, .sublevel [24, 32] 11, .window [7, 8, 10], .window [22, 32, 32, 32, 32, 32, 32, 32], .window [0, 0, 25], .window [0, 8, 17], .window [1, 8, 16], .window [13, 16, 16, 24]]
  weight := ![(3 / 520), (3 / 520), (1 / 260), (1 / 260), (1 / 260), (209 / 520), (209 / 520), (1 / 5), (15 / 52), (1 / 5), (1 / 10), (3 / 520), (3 / 520), (59 / 520), (1 / 5), (1 / 5), (153 / 260), (1 / 260)]
  measured := [0, 8, 16, 24, 32]
  low := (499 / 672)
  high := (2999 / 4032)

theorem alignedPhase010_verified : alignedPhase010.Verified ((416861 / 419328) : ℚ) := by
  decide +kernel

theorem alignedPhase010_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((499 / 672) : ℚ) : ℝ)≤β) (hr : β≤(((2999 / 4032) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase010_verified hl hr p).trans (show (((416861 / 419328) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase010, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase011 : PhysicalPhaseCertificate 16 37 8 where
  rows := ![.mono 5 6, .mono 6 7, .mono 7 8, .mono 13 14, .mono 14 15, .mono 15 16, .phase 0 1 5 (by decide), .window [0, 9, 16], .window [5, 16, 16, 32], .window [13, 16, 32, 32, 32, 32], .window [0, 1, 24], .window [17, 24, 24, 24, 24], .window [0, 8, 17], .window [8, 8, 9], .window [0, 0, 25], .sublevel [32, 33, 33] 9]
  weight := ![(39 / 160), (39 / 160), (39 / 160), (7 / 64), (7 / 64), (7 / 64), (17 / 80), (13 / 160), (39 / 160), (7 / 64), (17 / 80), (23 / 160), (11 / 160), (19 / 80), (17 / 80), (17 / 160)]
  measured := [0, 8, 16, 24, 32]
  low := (2999 / 4032)
  high := (751 / 1008)

theorem alignedPhase011_verified : alignedPhase011.Verified ((14269 / 14336) : ℚ) := by
  decide +kernel

theorem alignedPhase011_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((2999 / 4032) : ℚ) : ℝ)≤β) (hr : β≤(((751 / 1008) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 5,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase011_verified hl hr p).trans (show (((14269 / 14336) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase011, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
