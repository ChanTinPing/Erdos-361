import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase046 : PhysicalPhaseCertificate 31 49 8 where
  rows := ![.mono 0 1, .mono 6 7, .mono 7 8, .mono 10 11, .mono 11 12, .mono 12 13, .mono 13 14, .mono 14 15, .mono 15 16, .mono 18 19, .mono 19 20, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .mono 41 42, .span 48, .phase 0 1 6 (by decide), .phase 0 2 6 (by decide), .sublevel [25, 32] 0, .window [0, 2, 32], .window [0, 26, 32, 32], .window [0, 10, 24], .window [18, 24, 24, 24], .sublevel [16, 41] 0, .sublevel [33, 34] 10, .window [9, 9, 16], .window [6, 16, 34, 34], .window [8, 8, 18], .window [16, 17, 17, 40], .window [16, 40, 40, 40, 40, 40, 42]]
  weight := ![(11 / 158), (23 / 316), (23 / 316), (91 / 316), (91 / 316), (91 / 316), (91 / 316), (91 / 316), (91 / 316), (291 / 2528), (291 / 2528), (291 / 2528), (291 / 2528), (291 / 2528), (291 / 2528), (25 / 316), 1, (11 / 158), (17 / 79), (11 / 158), (17 / 79), (17 / 79), (181 / 316), (23 / 2528), (47 / 316), (11 / 158), (11 / 316), (23 / 316), (203 / 632), (11 / 316), (43 / 316)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (379 / 648)
  high := (5317 / 9072)

theorem alignedPhase046_verified : alignedPhase046.Verified ((1632115 / 1638144) : ℚ) := by
  decide +kernel

theorem alignedPhase046_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((379 / 648) : ℚ) : ℝ)≤β) (hr : β≤(((5317 / 9072) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase046_verified hl hr p).trans (show (((1632115 / 1638144) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase046, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase047 : PhysicalPhaseCertificate 24 49 8 where
  rows := ![.mono 0 1, .mono 9 10, .mono 10 11, .mono 11 12, .mono 16 17, .mono 24 25, .mono 27 28, .mono 28 29, .mono 29 30, .mono 30 31, .mono 31 32, .mono 45 46, .mono 46 47, .span 48, .mono 47 48, .phase 0 1 6 (by decide), .sublevel [33, 33] 9, .sublevel [40, 40] 23, .sublevel [40, 40, 45] 12, .window [23, 27, 32, 32, 32], .window [0, 9, 24], .window [8, 8, 17], .sublevel [40, 41, 41] 9, .window [16, 16, 17, 41]]
  weight := ![(19 / 35), (3 / 70), (3 / 70), (3 / 70), (2 / 35), (19 / 35), (4 / 35), (4 / 35), (4 / 35), (4 / 35), (4 / 35), (3 / 70), (3 / 70), (67 / 70), (3 / 70), (19 / 35), (19 / 70), (4 / 35), (3 / 70), (4 / 35), 1, (8 / 35), (1 / 7), (9 / 35)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (5317 / 9072)
  high := (37 / 63)

theorem alignedPhase047_verified : alignedPhase047.Verified ((500735 / 508032) : ℚ) := by
  decide +kernel

theorem alignedPhase047_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((5317 / 9072) : ℚ) : ℝ)≤β) (hr : β≤(((37 / 63) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase047_verified hl hr p).trans (show (((500735 / 508032) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase047, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
