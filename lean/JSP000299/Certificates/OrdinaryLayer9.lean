import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary023 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 6], .window [1, 2, 4], .window [0, 3, 7, 7], .window [0, 5, 5, 7], .window [1, 4, 4, 8], .window [2, 2, 6, 7], .window [2, 4, 4, 7], .window [3, 3, 5, 6], .window [2, 3, 6, 8, 8], .upper]
  weights := ![(25 / 69), (29 / 69), (16 / 69), (28 / 69), (5 / 23), (4 / 69), (5 / 69), (13 / 69), (9 / 23), (54 / 23)]
  low := (37 / 90)
  high := (175 / 423)

theorem ordinary023_verified : ordinary023.Verified ((1050 / 1081) : ℚ) := by
  decide +kernel

theorem ordinary023_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((37 / 90) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 423) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary023_verified hl hr p).trans (by norm_num)

def ordinary024 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [1, 3, 3], .window [3, 4, 7, 8, 8, 8, 8], .window [3, 7, 7, 7, 7, 7, 8], .window [5, 5, 6, 7, 7, 8, 8], .window [6, 6, 6, 6, 7, 7, 8], .upper]
  weights := ![(16 / 89), (437 / 979), (366 / 979), (542 / 979), (261 / 979), (71 / 979), (20 / 979), (271 / 979), (133 / 979), (207 / 89)]
  low := (175 / 423)
  high := (46 / 111)

theorem ordinary024_verified : ordinary024.Verified ((3174 / 3293) : ℚ) := by
  decide +kernel

theorem ordinary024_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((175 / 423) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 111) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary024_verified hl hr p).trans (by norm_num)

def ordinary025 : OrdinaryCertificate 9 9 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [2, 3, 7, 8, 8, 8], .window [3, 5, 5, 7, 8, 8], .window [3, 5, 6, 7, 7, 8], .window [6, 6, 6, 6, 6, 6], .upper]
  weights := ![(4 / 11), (3 / 11), (4 / 11), (7 / 11), (1 / 11), (2 / 11), (4 / 11), (1 / 22), (51 / 22)]
  low := (46 / 111)
  high := (101 / 243)

theorem ordinary025_verified : ordinary025.Verified ((1717 / 1782) : ℚ) := by
  decide +kernel

theorem ordinary025_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((46 / 111) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 243) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary025_verified hl hr p).trans (by norm_num)

def ordinary026 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [1, 3, 6, 8, 8], .window [1, 5, 6, 7, 7], .window [2, 2, 7, 7, 8], .window [2, 4, 6, 6, 8], .window [3, 3, 6, 6, 8], .window [4, 4, 5, 5, 8], .upper]
  weights := ![(20 / 43), (23 / 43), (11 / 43), (15 / 43), (17 / 43), (9 / 86), (3 / 43), (5 / 86), (3 / 43), (99 / 43)]
  low := (101 / 243)
  high := (64 / 153)

theorem ordinary026_verified : ordinary026.Verified ((704 / 731) : ℚ) := by
  decide +kernel

theorem ordinary026_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((101 / 243) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 153) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary026_verified hl hr p).trans (by norm_num)

def ordinary027 : OrdinaryCertificate 6 9 where
  rows := ![.window [0, 1, 7, 8], .window [0, 5, 5, 6], .window [1, 2, 6, 7], .window [2, 3, 3, 8], .window [4, 4, 4, 4], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4), (9 / 4)]
  low := (64 / 153)
  high := (53 / 126)

theorem ordinary027_verified : ordinary027.Verified ((53 / 56) : ℚ) := by
  decide +kernel

theorem ordinary027_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((64 / 153) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 126) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary027_verified hl hr p).trans (by norm_num)

def ordinary028 : OrdinaryCertificate 6 9 where
  rows := ![.window [0, 1, 7, 8], .window [0, 5, 5, 6], .window [1, 2, 6, 7], .window [2, 3, 3, 8], .window [4, 4, 4, 4], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 4), (9 / 4)]
  low := (53 / 126)
  high := (175 / 414)

theorem ordinary028_verified : ordinary028.Verified ((175 / 184) : ℚ) := by
  decide +kernel

theorem ordinary028_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((53 / 126) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 414) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary028_verified hl hr p).trans (by norm_num)

def ordinary029 : OrdinaryCertificate 9 9 where
  rows := ![.window [0, 1, 7, 8], .window [0, 3, 6, 7], .window [0, 5, 5, 6], .window [1, 2, 6, 7], .window [1, 3, 4, 8], .window [1, 3, 5, 7], .window [2, 2, 4, 8], .window [4, 4, 4, 4], .upper]
  weights := ![(1 / 5), (2 / 5), (2 / 5), (1 / 5), (2 / 5), (1 / 5), (2 / 5), (1 / 20), (9 / 4)]
  low := (175 / 414)
  high := (23 / 54)

theorem ordinary029_verified : ordinary029.Verified ((23 / 24) : ℚ) := by
  decide +kernel

theorem ordinary029_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((175 / 414) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 54) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary029_verified hl hr p).trans (by norm_num)

def ordinary030 : OrdinaryCertificate 7 9 where
  rows := ![.window [0, 2, 6, 8], .window [0, 4, 5, 7], .window [1, 3, 4, 8], .window [1, 3, 5, 7], .window [1, 4, 5, 6], .window [2, 3, 4, 7], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (9 / 4)]
  low := (23 / 54)
  high := (3 / 7)

theorem ordinary030_verified : ordinary030.Verified ((27 / 28) : ℚ) := by
  decide +kernel

theorem ordinary030_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((23 / 54) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((3 / 7) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary030_verified hl hr p).trans (by norm_num)

def ordinary031 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [1, 2, 3], .window [0, 5, 7, 7, 8, 8], .window [2, 4, 6, 7, 8, 8], .window [3, 4, 4, 8, 8, 8], .window [3, 5, 6, 6, 7, 8], .window [4, 4, 5, 7, 7, 8], .window [4, 4, 6, 7, 7, 7], .upper]
  weights := ![(35 / 69), (10 / 23), (34 / 69), (4 / 69), (5 / 69), (7 / 69), (28 / 69), (2 / 69), (8 / 69), (51 / 23)]
  low := (3 / 7)
  high := (461 / 1071)

theorem ordinary031_verified : ordinary031.Verified ((461 / 483) : ℚ) := by
  decide +kernel

theorem ordinary031_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((3 / 7) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1071) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary031_verified hl hr p).trans (by norm_num)

def ordinary032 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [1, 2, 3], .window [0, 5, 7, 7, 8, 8], .window [2, 4, 6, 7, 8, 8], .window [3, 4, 4, 8, 8, 8], .window [3, 5, 6, 6, 7, 8], .window [4, 4, 5, 7, 7, 8], .window [4, 4, 6, 7, 7, 7], .upper]
  weights := ![(35 / 69), (10 / 23), (34 / 69), (4 / 69), (5 / 69), (7 / 69), (28 / 69), (2 / 69), (8 / 69), (51 / 23)]
  low := (461 / 1071)
  high := (101 / 234)

theorem ordinary032_verified : ordinary032.Verified ((1717 / 1794) : ℚ) := by
  decide +kernel

theorem ordinary032_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((461 / 1071) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 234) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary032_verified hl hr p).trans (by norm_num)

def ordinary033 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [1, 2, 3], .window [2, 2, 2], .window [0, 3, 7, 7, 8], .window [1, 4, 4, 8, 8], .window [1, 6, 6, 6, 6], .window [3, 4, 5, 5, 8], .window [4, 4, 4, 6, 7], .upper]
  weights := ![(2 / 5), (3 / 20), (1 / 4), (1 / 5), (9 / 20), (1 / 8), (9 / 40), (3 / 10), (1 / 10), (11 / 5)]
  low := (101 / 234)
  high := (35 / 81)

theorem ordinary033_verified : ordinary033.Verified ((77 / 81) : ℚ) := by
  decide +kernel

theorem ordinary033_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((101 / 234) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary033_verified hl hr p).trans (by norm_num)

def ordinary034 : OrdinaryCertificate 7 9 where
  rows := ![.window [0, 1, 5], .window [2, 2, 2], .window [0, 4, 6, 7, 8], .window [1, 3, 5, 8, 8], .window [2, 4, 4, 7, 8], .window [3, 3, 6, 6, 7], .upper]
  weights := ![(4 / 5), (1 / 5), (1 / 5), (1 / 5), (2 / 5), (2 / 5), (11 / 5)]
  low := (35 / 81)
  high := (46 / 105)

theorem ordinary034_verified : ordinary034.Verified ((506 / 525) : ℚ) := by
  decide +kernel

theorem ordinary034_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((35 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 105) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary034_verified hl hr p).trans (by norm_num)

def ordinary035 : OrdinaryCertificate 9 9 where
  rows := ![.window [0, 0, 6], .window [1, 1, 4], .window [1, 2, 3], .window [2, 2, 2], .window [3, 4, 4, 7, 8, 8], .window [3, 4, 5, 7, 7, 8], .window [3, 5, 5, 5, 8, 8], .window [3, 5, 6, 6, 6, 8], .upper]
  weights := ![(1 / 2), (9 / 22), (2 / 11), (3 / 11), (2 / 33), (31 / 66), (4 / 33), (1 / 6), (24 / 11)]
  low := (46 / 105)
  high := (83 / 189)

theorem ordinary035_verified : ordinary035.Verified ((664 / 693) : ℚ) := by
  decide +kernel

theorem ordinary035_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((46 / 105) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 189) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary035_verified hl hr p).trans (by norm_num)

def ordinary036 : OrdinaryCertificate 9 9 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [1, 2, 3], .window [2, 2, 7, 7, 8, 8], .window [3, 4, 4, 7, 8, 8], .window [3, 4, 6, 6, 7, 8], .window [3, 5, 5, 6, 7, 8], .window [5, 5, 5, 5, 7, 7], .upper]
  weights := ![(7 / 11), (4 / 11), (4 / 11), (3 / 22), (1 / 11), (5 / 11), (1 / 11), (1 / 22), (24 / 11)]
  low := (83 / 189)
  high := (175 / 396)

theorem ordinary036_verified : ordinary036.Verified ((350 / 363) : ℚ) := by
  decide +kernel

theorem ordinary036_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((83 / 189) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 396) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary036_verified hl hr p).trans (by norm_num)

def ordinary037 : OrdinaryCertificate 9 9 where
  rows := ![.window [0, 0, 6], .window [0, 1, 5], .window [0, 3, 3], .window [1, 2, 3], .window [2, 2, 2], .window [4, 4, 5, 7, 7, 8, 8], .window [4, 4, 6, 6, 7, 8, 8], .window [5, 5, 6, 6, 7, 7, 7], .upper]
  weights := ![(1 / 29), (18 / 29), (9 / 29), (11 / 29), (6 / 29), (4 / 29), (21 / 58), (7 / 58), (63 / 29)]
  low := (175 / 396)
  high := (4 / 9)

theorem ordinary037_verified : ordinary037.Verified ((28 / 29) : ℚ) := by
  decide +kernel

theorem ordinary037_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((175 / 396) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((4 / 9) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary037_verified hl hr p).trans (by norm_num)

def ordinary038 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 0, 7, 8], .window [0, 4, 5, 6], .window [1, 1, 6, 7], .window [1, 2, 4, 8], .window [2, 2, 4, 7], .window [2, 3, 5, 5], .window [3, 3, 3, 6], .window [2, 6, 6, 6, 7, 8, 8], .window [3, 3, 7, 7, 7, 8, 8], .upper]
  weights := ![(208 / 737), (321 / 737), (203 / 737), (331 / 737), (85 / 737), (208 / 737), (129 / 737), (28 / 737), (71 / 737), (144 / 67)]
  low := (4 / 9)
  high := (313 / 702)

theorem ordinary038_verified : ordinary038.Verified ((2504 / 2613) : ℚ) := by
  decide +kernel

theorem ordinary038_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((4 / 9) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 702) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary038_verified hl hr p).trans (by norm_num)

def ordinary039 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 0, 7, 8], .window [0, 1, 7, 7], .window [0, 4, 5, 6], .window [1, 1, 6, 7], .window [1, 2, 4, 8], .window [2, 2, 5, 6], .window [3, 3, 3, 6], .window [4, 4, 6, 7, 7, 7, 8], .window [4, 5, 5, 5, 8, 8, 8], .upper]
  weights := ![(113 / 1005), (138 / 335), (73 / 201), (46 / 1005), (499 / 1005), (253 / 1005), (1 / 3), (2 / 335), (43 / 335), (144 / 67)]
  low := (313 / 702)
  high := (535 / 1197)

theorem ordinary039_verified : ordinary039.Verified ((8560 / 8911) : ℚ) := by
  decide +kernel

theorem ordinary039_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((313 / 702) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((535 / 1197) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary039_verified hl hr p).trans (by norm_num)

def ordinary040 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 6, 8], .window [0, 2, 5, 8], .window [0, 2, 6, 7], .window [0, 3, 5, 7], .window [0, 4, 5, 6], .window [1, 1, 5, 8], .window [1, 3, 4, 7], .window [2, 2, 5, 6], .window [2, 3, 6, 8, 8, 8, 8], .upper]
  weights := ![(12 / 67), (15 / 67), (9 / 67), (11 / 67), (20 / 67), (4 / 67), (47 / 67), (17 / 67), (9 / 67), (144 / 67)]
  low := (535 / 1197)
  high := (101 / 225)

theorem ordinary040_verified : ordinary040.Verified ((1616 / 1675) : ℚ) := by
  decide +kernel

theorem ordinary040_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((535 / 1197) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 225) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary040_verified hl hr p).trans (by norm_num)

def ordinary041 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 5], .window [2, 2, 2], .window [3, 3, 3, 6], .window [3, 4, 4, 4], .window [0, 0, 8, 8, 8], .window [1, 1, 6, 8, 8], .window [1, 2, 7, 7, 7], .window [2, 4, 5, 5, 8], .window [2, 4, 6, 6, 6], .upper]
  weights := ![(5 / 9), (37 / 504), (137 / 504), (31 / 168), (2 / 9), (1 / 18), (1 / 3), (2 / 9), (113 / 504), (15 / 7)]
  low := (101 / 225)
  high := (23 / 51)

theorem ordinary041_verified : ordinary041.Verified ((115 / 119) : ℚ) := by
  decide +kernel

theorem ordinary041_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((101 / 225) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 51) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary041_verified hl hr p).trans (by norm_num)

def ordinary042 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 1, 5], .window [2, 2, 2], .window [0, 0, 7, 8], .window [1, 3, 3, 8], .window [1, 1, 7, 7, 8], .window [1, 5, 6, 6, 6], .window [4, 4, 4, 6, 6], .window [2, 5, 5, 5, 8, 8], .window [3, 3, 6, 7, 7, 7], .upper]
  weights := ![(367 / 798), (445 / 1596), (431 / 1596), (503 / 1596), (5 / 57), (79 / 1596), (1 / 3), (87 / 532), (295 / 1596), (15 / 7)]
  low := (23 / 51)
  high := (175 / 387)

theorem ordinary042_verified : ordinary042.Verified ((125 / 129) : ℚ) := by
  decide +kernel

theorem ordinary042_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((23 / 51) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 387) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary042_verified hl hr p).trans (by norm_num)

def ordinary043 : OrdinaryCertificate 10 9 where
  rows := ![.window [1, 2, 3], .window [0, 4, 4, 7], .window [1, 1, 5, 8], .window [2, 3, 5, 5], .window [0, 0, 8, 8, 8], .window [0, 6, 6, 6, 6], .window [2, 3, 5, 7, 7], .window [2, 6, 6, 6, 6, 8, 8], .window [3, 4, 4, 7, 8, 8, 8], .endpointHigh 8 20]
  weights := ![(331 / 676), (1317 / 2704), (345 / 1352), (669 / 2704), (373 / 2704), (641 / 2704), (1 / 4), (35 / 2704), (35 / 2704), (45 / 169)]
  low := (175 / 387)
  high := (143 / 315)

theorem ordinary043_verified : ordinary043.Verified ((164 / 169) : ℚ) := by
  decide +kernel

theorem ordinary043_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((175 / 387) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((143 / 315) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary043_verified hl hr p).trans (by norm_num)

def ordinary044 : OrdinaryCertificate 10 9 where
  rows := ![.window [0, 0, 6], .window [0, 2, 4], .window [1, 1, 4], .window [0, 1, 7, 7], .window [1, 2, 6, 6], .window [2, 3, 5, 5], .window [3, 3, 3, 6], .window [3, 4, 4, 4], .span 8, .endpointLow 8 20]
  weights := ![(31 / 168), (11 / 84), (11 / 168), (1 / 2), (31 / 84), (1 / 2), (13 / 168), (15 / 56), (23 / 168), (145 / 168)]
  low := (143 / 315)
  high := (37 / 81)

theorem ordinary044_verified : ordinary044.Verified ((365 / 378) : ℚ) := by
  decide +kernel

theorem ordinary044_upper {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((143 / 315) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary044_verified hl hr p).trans (by norm_num)

def ordinaryLayer9Grid : OrdinaryGrid 22 9 where
  boundary := ![(37 / 90), (175 / 423), (46 / 111), (101 / 243), (64 / 153), (53 / 126), (175 / 414), (23 / 54), (3 / 7), (461 / 1071), (101 / 234), (35 / 81), (46 / 105), (83 / 189), (175 / 396), (4 / 9), (313 / 702), (535 / 1197), (101 / 225), (23 / 51), (175 / 387), (143 / 315), (37 / 81)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary023_upper hl hr p
    · exact ordinary024_upper hl hr p
    · exact ordinary025_upper hl hr p
    · exact ordinary026_upper hl hr p
    · exact ordinary027_upper hl hr p
    · exact ordinary028_upper hl hr p
    · exact ordinary029_upper hl hr p
    · exact ordinary030_upper hl hr p
    · exact ordinary031_upper hl hr p
    · exact ordinary032_upper hl hr p
    · exact ordinary033_upper hl hr p
    · exact ordinary034_upper hl hr p
    · exact ordinary035_upper hl hr p
    · exact ordinary036_upper hl hr p
    · exact ordinary037_upper hl hr p
    · exact ordinary038_upper hl hr p
    · exact ordinary039_upper hl hr p
    · exact ordinary040_upper hl hr p
    · exact ordinary041_upper hl hr p
    · exact ordinary042_upper hl hr p
    · exact ordinary043_upper hl hr p
    · exact ordinary044_upper hl hr p


theorem ordinaryLayer9_bound {β : ℝ} {x : Fin 9 → ℝ}
    (hl : (((37 / 90) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer9Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
