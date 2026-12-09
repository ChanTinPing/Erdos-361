import JSP000299.Certificates.PhysicalPhaseCertificate

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def alignedPhase036 : PhysicalPhaseCertificate 33 50 8 where
  rows := ![.mono 2 3, .mono 3 4, .mono 4 5, .mono 5 6, .mono 6 7, .mono 7 8, .mono 18 19, .mono 30 31, .mono 31 32, .mono 36 37, .mono 37 38, .mono 38 39, .mono 39 40, .endpointLow 49 5 11, .endpointHigh 49 2 14, .phase 0 1 7 (by decide), .phase 1 1 6 (by decide), .sublevel [34, 34] 10, .sublevel [36, 40] 18, .window [0, 1, 33], .window [0, 10, 24], .window [20, 24, 24, 24], .window [25, 25, 25, 25, 49], .sublevel [40, 48] 30, .window [7, 9, 18], .window [9, 9, 32, 42], .sublevel [48, 48, 48, 48] 19, .window [7, 32, 42, 42, 42, 42], .sublevel [30, 48] 20, .window [0, 17, 17], .window [17, 26, 41, 41, 41, 41], .window [31, 32, 32, 32, 41, 48, 48], .window [2, 16, 16]]
  weight := ![(137 / 581), (137 / 581), (137 / 581), (137 / 581), (137 / 581), (3760 / 6391), (1993 / 76692), (570 / 6391), (1336 / 6391), (2797 / 10956), (2797 / 10956), (2797 / 10956), (2797 / 10956), (143315 / 3240818), (710748 / 2546357), (2631 / 6391), (373 / 6391), (373 / 12782), (2797 / 10956), (2258 / 6391), (1119 / 12782), (6401 / 38346), (1129 / 12782), (271 / 3486), (592 / 1743), (131 / 19173), (1993 / 76692), (247 / 19173), (6401 / 38346), (1885 / 12782), (373 / 6391), (766 / 6391), (1880 / 6391)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (433 / 756)
  high := (5207 / 9072)

theorem alignedPhase036_verified : alignedPhase036.Verified ((7631026 / 7639071) : ℚ) := by
  decide +kernel

theorem alignedPhase036_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((433 / 756) : ℚ) : ℝ)≤β) (hr : β≤(((5207 / 9072) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase036_verified hl hr p).trans (show (((7631026 / 7639071) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase036, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase037 : PhysicalPhaseCertificate 8 50 8 where
  rows := ![.mono 0 1, .endpointLow 49 3 13, .phase 0 1 7 (by decide), .window [0, 1, 33], .window [17, 33, 33, 33, 33], .window [0, 9, 25], .sublevel [17, 41] 0, .sublevel [33, 41, 41] 0]
  weight := ![(9 / 17), 1, 1, (8 / 17), (2 / 17), 1, (15 / 17), (1 / 17)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (5207 / 9072)
  high := (2609 / 4536)

theorem alignedPhase037_verified : alignedPhase037.Verified ((7983173 / 8019648) : ℚ) := by
  decide +kernel

theorem alignedPhase037_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((5207 / 9072) : ℚ) : ℝ)≤β) (hr : β≤(((2609 / 4536) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase037_verified hl hr p).trans (show (((7983173 / 8019648) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase037, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase038 : PhysicalPhaseCertificate 26 50 8 where
  rows := ![.mono 0 1, .mono 7 8, .mono 18 19, .mono 19 20, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .span 49, .endpointLow 49 2 14, .phase 0 1 7 (by decide), .phase 1 1 6 (by decide), .sublevel [25, 33] 0, .window [0, 1, 33], .window [0, 10, 24], .window [19, 24, 24, 24], .window [25, 25, 25, 25, 49], .window [7, 9, 18], .sublevel [40, 48, 48] 21, .window [9, 9, 32, 41], .window [8, 18, 41, 41, 41], .window [0, 17, 17], .window [17, 17, 17, 40], .sublevel [34, 42] 18, .window [2, 16, 16], .window [16, 25, 26, 41, 41]]
  weight := ![(31 / 144), (1 / 6), (1 / 12), (13 / 96), (13 / 96), (1 / 96), (1 / 96), (1 / 96), (781 / 4824), (19145 / 38592), (3 / 4), (1 / 12), (31 / 144), (65 / 144), (1 / 12), (5 / 96), (53 / 576), (1 / 6), (1 / 8), (1 / 4), (1 / 12), (7 / 48), (1 / 8), (1 / 12), (1 / 12), (1 / 12)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (2609 / 4536)
  high := (83 / 144)

theorem alignedPhase038_verified : alignedPhase038.Verified ((173023 / 173664) : ℚ) := by
  decide +kernel

theorem alignedPhase038_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((2609 / 4536) : ℚ) : ℝ)≤β) (hr : β≤(((83 / 144) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase038_verified hl hr p).trans (show (((173023 / 173664) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase038, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

def alignedPhase039 : PhysicalPhaseCertificate 25 49 8 where
  rows := ![.mono 2 3, .mono 3 4, .mono 20 21, .mono 21 22, .mono 22 23, .mono 23 24, .phase 0 1 6 (by decide), .phase 1 1 6 (by decide), .sublevel [30, 32] 4, .window [20, 32, 32, 32, 32], .sublevel [40, 48] 30, .window [0, 10, 24], .window [4, 24, 24, 48, 48], .window [2, 16, 16], .window [40, 40, 40, 40, 40, 40, 40, 48, 48], .window [0, 17, 17], .window [0, 0, 34], .sublevel [30, 48] 20, .window [9, 9, 16], .window [8, 8, 18], .window [8, 16, 26, 41], .window [1, 8, 25], .window [0, 8, 26], .window [8, 8, 33, 42], .window [8, 24, 32, 42, 42]]
  weight := ![(10 / 61), (10 / 61), (53 / 1220), (53 / 1220), (53 / 1220), (53 / 1220), (14 / 61), (12 / 61), (947 / 2440), (733 / 9760), (4097 / 9760), (12 / 61), (547 / 2440), (22 / 61), (489 / 9760), (1 / 61), (12 / 61), (309 / 9760), (1 / 61), (12 / 61), (2 / 61), (2 / 61), (10 / 61), (2 / 61), (5 / 61)]
  measured := [0, 8, 16, 24, 32, 40, 48]
  low := (83 / 144)
  high := (655 / 1134)

theorem alignedPhase039_verified : alignedPhase039.Verified ((368765 / 368928) : ℚ) := by
  decide +kernel

theorem alignedPhase039_upper {β : ℝ} {z : ℕ→ℝ}
    (hl : (((83 / 144) : ℚ) : ℝ)≤β) (hr : β≤(((655 / 1134) : ℚ) : ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β 8 z) :
    (∑ j∈Finset.range 7,z (8*j))≤1 := by
  have H := (PhysicalPhaseCertificate.sound alignedPhase039_verified hl hr p).trans (show (((368765 / 368928) : ℚ) : ℝ)≤1 by norm_num)
  simpa [ alignedPhase039, Function.comp_def, Finset.sum_range_succ, add_assoc] using H

end JSP000299.Certificates.FiveSeven
