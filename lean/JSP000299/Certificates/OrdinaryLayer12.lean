import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary093 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 8], .window [3, 3, 3], .window [0, 6, 6, 10], .window [1, 6, 6, 9], .window [2, 4, 5, 11], .window [2, 4, 7, 9], .window [2, 5, 5, 10], .window [2, 4, 7, 11, 11], .window [5, 6, 6, 7, 11], .window [5, 6, 6, 8, 10], .window [4, 5, 9, 10, 10, 10], .window [5, 6, 9, 9, 9, 10], .upper]
  weights := ![(25 / 27), (1 / 3), (2 / 27), (2 / 27), (1 / 27), (11 / 27), (5 / 27), (10 / 27), (2 / 9), (2 / 27), (5 / 27), (1 / 9), 3]
  low := (37 / 117)
  high := (143 / 450)

theorem ordinary093_verified : ordinary093.Verified ((143 / 150) : ℚ) := by
  decide +kernel

theorem ordinary093_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((37 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((143 / 450) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary093_verified hl hr p).trans (by norm_num)

def ordinary094 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 8], .window [3, 3, 3], .window [0, 6, 6, 10], .window [1, 6, 6, 9], .window [2, 4, 5, 11], .window [2, 4, 7, 9], .window [2, 5, 5, 10], .window [2, 4, 7, 11, 11], .window [5, 6, 6, 7, 11], .window [5, 6, 6, 8, 10], .window [4, 5, 9, 10, 10, 10], .window [5, 6, 9, 9, 9, 10], .upper]
  weights := ![(25 / 27), (1 / 3), (2 / 27), (2 / 27), (1 / 27), (11 / 27), (5 / 27), (10 / 27), (2 / 9), (2 / 27), (5 / 27), (1 / 9), 3]
  low := (143 / 450)
  high := (43 / 135)

theorem ordinary094_verified : ordinary094.Verified ((43 / 45) : ℚ) := by
  decide +kernel

theorem ordinary094_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((143 / 450) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 135) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary094_verified hl hr p).trans (by norm_num)

def ordinary095 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 8], .window [3, 3, 3], .window [0, 6, 6, 10], .window [1, 6, 6, 9], .window [2, 4, 5, 11], .window [2, 4, 7, 9], .window [2, 5, 5, 10], .window [2, 4, 7, 11, 11], .window [5, 6, 6, 7, 11], .window [5, 6, 6, 8, 10], .window [4, 5, 9, 10, 10, 10], .window [5, 6, 9, 9, 9, 10], .upper]
  weights := ![(25 / 27), (1 / 3), (2 / 27), (2 / 27), (1 / 27), (11 / 27), (5 / 27), (10 / 27), (2 / 9), (2 / 27), (5 / 27), (1 / 9), 3]
  low := (43 / 135)
  high := (175 / 549)

theorem ordinary095_verified : ordinary095.Verified ((175 / 183) : ℚ) := by
  decide +kernel

theorem ordinary095_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((43 / 135) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 549) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary095_verified hl hr p).trans (by norm_num)

def ordinary096 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 9], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [1, 8, 9, 10, 10, 11, 11], .window [2, 8, 9, 9, 10, 11, 11], .window [2, 9, 9, 10, 10, 10, 10], .window [4, 9, 9, 9, 9, 9, 11], .window [5, 7, 7, 9, 10, 11, 11], .window [6, 6, 8, 9, 10, 10, 11], .window [7, 7, 8, 8, 9, 10, 11], .upper]
  weights := ![(20 / 377), (337 / 377), (330 / 377), (28 / 377), (349 / 1131), (47 / 377), (19 / 754), (19 / 754), (12 / 377), (40 / 377), (47 / 754), (297 / 754), (116 / 39)]
  low := (175 / 549)
  high := (23 / 72)

theorem ordinary096_verified : ordinary096.Verified ((667 / 702) : ℚ) := by
  decide +kernel

theorem ordinary096_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((175 / 549) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary096_verified hl hr p).trans (by norm_num)

def ordinary097 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 8], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [0, 7, 9, 10, 10, 11], .window [0, 8, 8, 9, 11, 11], .window [1, 5, 9, 10, 11, 11], .window [1, 7, 7, 10, 11, 11], .window [2, 5, 9, 10, 10, 11], .window [5, 7, 7, 9, 9, 10], .window [6, 6, 8, 8, 9, 10], .upper]
  weights := ![(41 / 203), (129 / 203), (15 / 29), (74 / 203), (43 / 203), (1 / 203), (32 / 203), (3 / 203), (54 / 203), (24 / 203), (47 / 203), (7 / 29), (86 / 29)]
  low := (23 / 72)
  high := (101 / 315)

theorem ordinary097_verified : ordinary097.Verified ((8686 / 9135) : ℚ) := by
  decide +kernel

theorem ordinary097_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((23 / 72) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 315) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary097_verified hl hr p).trans (by norm_num)

def ordinary098 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 3, 6], .window [0, 4, 5], .window [1, 2, 6], .window [3, 3, 3], .window [0, 7, 8, 8, 11], .window [1, 2, 10, 10, 11], .window [1, 7, 8, 9, 9], .window [2, 3, 9, 9, 11], .window [2, 4, 7, 10, 11], .window [2, 5, 8, 9, 10], .window [4, 4, 5, 10, 11], .window [5, 5, 7, 7, 10], .upper]
  weights := ![(9 / 19), (9 / 38), (10 / 19), (5 / 38), (11 / 38), (3 / 19), (6 / 19), (5 / 38), (3 / 38), (2 / 19), (13 / 38), (3 / 19), (56 / 19)]
  low := (101 / 315)
  high := (29 / 90)

theorem ordinary098_verified : ordinary098.Verified ((812 / 855) : ℚ) := by
  decide +kernel

theorem ordinary098_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((101 / 315) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 90) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary098_verified hl hr p).trans (by norm_num)

def ordinary099 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 3, 6], .window [0, 4, 5], .window [1, 2, 6], .window [3, 3, 3], .window [0, 7, 8, 8, 11], .window [1, 2, 10, 10, 11], .window [1, 7, 8, 9, 9], .window [2, 3, 9, 9, 11], .window [2, 4, 7, 10, 11], .window [2, 5, 8, 9, 10], .window [4, 4, 5, 10, 11], .window [5, 5, 7, 7, 10], .upper]
  weights := ![(9 / 19), (9 / 38), (10 / 19), (5 / 38), (11 / 38), (3 / 19), (6 / 19), (5 / 38), (3 / 38), (2 / 19), (13 / 38), (3 / 19), (56 / 19)]
  low := (29 / 90)
  high := (32 / 99)

theorem ordinary099_verified : ordinary099.Verified ((1792 / 1881) : ℚ) := by
  decide +kernel

theorem ordinary099_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((29 / 90) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((32 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary099_verified hl hr p).trans (by norm_num)

def ordinary100 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 2, 9, 10], .window [0, 3, 7, 11], .window [0, 5, 7, 9], .window [1, 4, 6, 10], .window [1, 4, 8, 8], .window [2, 3, 5, 11], .window [2, 3, 6, 10], .window [2, 5, 6, 8], .window [3, 5, 5, 8], .window [1, 7, 8, 9, 9], .window [2, 6, 6, 9, 11], .window [2, 4, 9, 10, 11, 11], .upper]
  weights := ![(7 / 62), (12 / 31), (1 / 2), (16 / 31), (23 / 62), (21 / 62), (8 / 31), (4 / 31), (1 / 62), (7 / 62), (3 / 62), (7 / 62), (90 / 31)]
  low := (32 / 99)
  high := (35 / 108)

theorem ordinary100_verified : ordinary100.Verified ((175 / 186) : ℚ) := by
  decide +kernel

theorem ordinary100_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((32 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary100_verified hl hr p).trans (by norm_num)

def ordinary101 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 2, 9, 10], .window [0, 4, 6, 11], .window [1, 2, 7, 11], .window [1, 4, 8, 8], .window [1, 6, 6, 8], .window [2, 3, 5, 11], .window [2, 4, 5, 10], .window [3, 4, 4, 10], .window [3, 5, 6, 7], .window [7, 7, 8, 8, 8, 10, 11], .window [7, 7, 8, 8, 9, 9, 11], .upper]
  weights := ![(288 / 623), (283 / 623), (52 / 623), (86 / 623), (148 / 623), (101 / 623), (113 / 623), (141 / 623), (141 / 623), (369 / 623), (58 / 623), (26 / 623), (258 / 89)]
  low := (35 / 108)
  high := (46 / 141)

theorem ordinary101_verified : ordinary101.Verified ((3956 / 4183) : ℚ) := by
  decide +kernel

theorem ordinary101_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((35 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 141) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary101_verified hl hr p).trans (by norm_num)

def ordinary102 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 4, 7, 10], .window [0, 6, 7, 8], .window [1, 3, 8, 9], .window [1, 6, 6, 8], .window [2, 3, 5, 11], .window [2, 3, 6, 10], .window [2, 4, 7, 8], .window [2, 5, 5, 9], .window [3, 4, 5, 9], .window [1, 5, 8, 10, 11, 11], .window [7, 7, 7, 7, 7, 11], .upper]
  weights := ![(104 / 261), (122 / 261), (35 / 261), (43 / 261), (67 / 261), (56 / 261), (92 / 261), (23 / 87), (44 / 261), (70 / 261), (47 / 261), (7 / 261), (84 / 29)]
  low := (46 / 141)
  high := (323 / 990)

theorem ordinary102_verified : ordinary102.Verified ((4522 / 4785) : ℚ) := by
  decide +kernel

theorem ordinary102_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((46 / 141) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 990) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary102_verified hl hr p).trans (by norm_num)

def ordinary103 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 4, 7, 10], .window [0, 6, 7, 8], .window [1, 3, 8, 9], .window [1, 6, 6, 8], .window [2, 3, 5, 11], .window [2, 3, 6, 10], .window [2, 4, 7, 8], .window [2, 5, 5, 9], .window [3, 4, 5, 9], .window [1, 5, 8, 10, 11, 11], .window [7, 7, 7, 7, 7, 11], .upper]
  weights := ![(104 / 261), (122 / 261), (35 / 261), (43 / 261), (67 / 261), (56 / 261), (92 / 261), (23 / 87), (44 / 261), (70 / 261), (47 / 261), (7 / 261), (84 / 29)]
  low := (323 / 990)
  high := (53 / 162)

theorem ordinary103_verified : ordinary103.Verified ((742 / 783) : ℚ) := by
  decide +kernel

theorem ordinary103_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((323 / 990) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 162) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary103_verified hl hr p).trans (by norm_num)

def ordinary104 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 4, 7, 10], .window [0, 6, 7, 8], .window [1, 3, 8, 9], .window [1, 6, 6, 8], .window [2, 3, 5, 11], .window [2, 3, 6, 10], .window [2, 4, 7, 8], .window [2, 5, 5, 9], .window [3, 4, 5, 9], .window [1, 5, 8, 10, 11, 11], .window [7, 7, 7, 7, 7, 11], .upper]
  weights := ![(104 / 261), (122 / 261), (35 / 261), (43 / 261), (67 / 261), (56 / 261), (92 / 261), (23 / 87), (44 / 261), (70 / 261), (47 / 261), (7 / 261), (84 / 29)]
  low := (53 / 162)
  high := (175 / 531)

theorem ordinary104_verified : ordinary104.Verified ((4900 / 5133) : ℚ) := by
  decide +kernel

theorem ordinary104_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((53 / 162) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 531) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary104_verified hl hr p).trans (by norm_num)

def ordinary105 : OrdinaryCertificate 12 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 5, 6, 10], .window [1, 3, 7, 10], .window [1, 5, 6, 9], .window [2, 3, 5, 11], .window [2, 4, 7, 8], .window [2, 6, 6, 7], .window [3, 3, 6, 9], .window [3, 4, 6, 8], .window [3, 4, 9, 10, 10, 11, 11], .window [3, 8, 8, 9, 9, 10, 11], .upper]
  weights := ![(1 / 2), (1 / 2), (9 / 34), (4 / 17), (9 / 34), (62 / 85), (1 / 170), (13 / 170), (3 / 17), (8 / 85), (4 / 85), (246 / 85)]
  low := (175 / 531)
  high := (683 / 2070)

theorem ordinary105_verified : ordinary105.Verified ((28003 / 29325) : ℚ) := by
  decide +kernel

theorem ordinary105_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((175 / 531) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((683 / 2070) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary105_verified hl hr p).trans (by norm_num)

def ordinary106 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 9, 11], .window [0, 4, 7, 10], .window [0, 5, 8, 8], .window [1, 3, 7, 10], .window [1, 5, 6, 9], .window [2, 3, 6, 10], .window [2, 4, 5, 10], .window [2, 4, 7, 8], .window [2, 6, 6, 7], .window [3, 3, 4, 11], .window [3, 5, 5, 8], .window [2, 5, 9, 10, 10, 11, 11], .upper]
  weights := ![(38 / 85), (49 / 170), (9 / 34), (12 / 85), (7 / 17), (21 / 85), (7 / 170), (2 / 5), (29 / 170), (23 / 85), (6 / 85), (12 / 85), (246 / 85)]
  low := (683 / 2070)
  high := (101 / 306)

theorem ordinary106_verified : ordinary106.Verified ((4141 / 4335) : ℚ) := by
  decide +kernel

theorem ordinary106_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((683 / 2070) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 306) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary106_verified hl hr p).trans (by norm_num)

def ordinary107 : OrdinaryCertificate 13 12 where
  rows := ![.window [1, 4, 4], .window [3, 3, 3], .window [0, 0, 10, 11], .window [0, 5, 5, 11], .window [1, 6, 7, 7], .window [2, 2, 7, 10], .window [0, 5, 9, 9, 10], .window [1, 2, 10, 10, 10], .window [1, 8, 8, 8, 8], .window [2, 2, 7, 11, 11], .window [4, 5, 5, 9, 10], .window [6, 6, 6, 6, 9], .upper]
  weights := ![(787 / 1764), (1 / 3), (95 / 441), (95 / 441), (115 / 441), (19 / 98), (52 / 147), (19 / 441), (1 / 4), (251 / 882), (95 / 882), (163 / 882), (26 / 9)]
  low := (101 / 306)
  high := (1 / 3)

theorem ordinary107_verified : ordinary107.Verified ((26 / 27) : ℚ) := by
  decide +kernel

theorem ordinary107_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((101 / 306) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((1 / 3) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary107_verified hl hr p).trans (by norm_num)

def ordinary108 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [1, 1, 6], .window [1, 2, 5], .window [2, 3, 3], .window [3, 5, 6, 9, 11, 11], .window [3, 5, 6, 10, 10, 11], .window [3, 7, 8, 8, 9, 10], .window [4, 4, 8, 8, 10, 11], .window [4, 5, 7, 9, 9, 11], .window [5, 5, 7, 9, 9, 10], .window [5, 6, 7, 8, 8, 11], .upper]
  weights := ![(41 / 87), (46 / 87), (16 / 87), (14 / 87), (9 / 29), (5 / 58), (16 / 87), (19 / 174), (65 / 174), (22 / 87), (13 / 87), (1 / 58), (82 / 29)]
  low := (1 / 3)
  high := (313 / 936)

theorem ordinary108_verified : ordinary108.Verified ((12833 / 13572) : ℚ) := by
  decide +kernel

theorem ordinary108_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((1 / 3) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 936) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary108_verified hl hr p).trans (by norm_num)

def ordinary109 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [1, 1, 6], .window [1, 2, 5], .window [2, 3, 3], .window [3, 5, 6, 9, 11, 11], .window [3, 5, 6, 10, 10, 11], .window [3, 7, 8, 8, 9, 10], .window [4, 4, 8, 8, 10, 11], .window [4, 5, 7, 9, 9, 11], .window [5, 5, 7, 9, 9, 10], .window [5, 6, 7, 8, 8, 11], .upper]
  weights := ![(41 / 87), (46 / 87), (16 / 87), (14 / 87), (9 / 29), (5 / 58), (16 / 87), (19 / 174), (65 / 174), (22 / 87), (13 / 87), (1 / 58), (82 / 29)]
  low := (313 / 936)
  high := (461 / 1377)

theorem ordinary109_verified : ordinary109.Verified ((37802 / 39933) : ℚ) := by
  decide +kernel

theorem ordinary109_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((313 / 936) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1377) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary109_verified hl hr p).trans (by norm_num)

def ordinary110 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 8], .window [0, 4, 4], .window [1, 1, 6], .window [1, 2, 5], .window [2, 2, 4], .window [3, 3, 9, 9, 10, 11], .window [3, 6, 6, 10, 10, 10], .window [3, 6, 9, 9, 9, 9], .window [4, 4, 5, 10, 11, 11], .window [5, 5, 6, 8, 10, 11], .window [6, 7, 7, 7, 7, 11], .window [7, 7, 7, 8, 8, 8], .upper]
  weights := ![(10 / 29), (9 / 29), (291 / 841), (259 / 841), (291 / 841), (771 / 1682), (105 / 1682), (35 / 1682), (14 / 841), (284 / 841), (287 / 1682), (89 / 841), (82 / 29)]
  low := (461 / 1377)
  high := (175 / 522)

theorem ordinary110_verified : ordinary110.Verified ((7175 / 7569) : ℚ) := by
  decide +kernel

theorem ordinary110_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((461 / 1377) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 522) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary110_verified hl hr p).trans (by norm_num)

def ordinary111 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 8], .window [0, 2, 6], .window [0, 3, 5], .window [1, 2, 5], .window [1, 3, 4], .window [2, 2, 4], .window [3, 7, 7, 8, 10, 11, 11], .window [5, 5, 6, 8, 11, 11, 11], .window [5, 6, 8, 9, 9, 10, 10], .window [5, 7, 7, 7, 9, 11, 11], .window [6, 7, 7, 7, 8, 11, 11], .window [6, 7, 8, 8, 8, 10, 10], .upper]
  weights := ![(29 / 115), (52 / 115), (1 / 23), (21 / 115), (94 / 115), (21 / 115), (16 / 115), (2 / 23), (2 / 5), (1 / 5), (7 / 230), (7 / 230), (324 / 115)]
  low := (175 / 522)
  high := (757 / 2250)

theorem ordinary111_verified : ordinary111.Verified ((13626 / 14375) : ℚ) := by
  decide +kernel

theorem ordinary111_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((175 / 522) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((757 / 2250) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary111_verified hl hr p).trans (by norm_num)

def ordinary112 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 8], .window [0, 1, 7], .window [0, 4, 4], .window [1, 2, 5], .window [2, 3, 3], .window [4, 4, 6, 10, 11, 11, 11], .window [4, 4, 8, 8, 11, 11, 11], .window [4, 6, 7, 10, 10, 10, 10], .window [5, 6, 8, 9, 9, 9, 11], .window [5, 7, 7, 7, 10, 10, 11], .window [5, 8, 8, 8, 8, 10, 10], .window [6, 6, 6, 8, 9, 11, 11], .upper]
  weights := ![(8 / 115), (1 / 2), (83 / 230), (1 / 2), (1 / 2), (13 / 276), (83 / 2760), (57 / 460), (749 / 2760), (173 / 1380), (19 / 184), (171 / 920), (324 / 115)]
  low := (757 / 2250)
  high := (64 / 189)

theorem ordinary112_verified : ordinary112.Verified ((768 / 805) : ℚ) := by
  decide +kernel

theorem ordinary112_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((757 / 2250) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 189) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary112_verified hl hr p).trans (by norm_num)

def ordinary113 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 9, 11], .window [0, 0, 10, 10], .window [0, 6, 6, 8], .window [1, 2, 6, 11], .window [1, 3, 7, 9], .window [2, 2, 7, 9], .window [2, 2, 8, 8], .window [2, 3, 5, 10], .window [2, 3, 7, 8], .window [4, 4, 4, 8], .window [5, 5, 5, 5], .window [1, 3, 10, 10, 11, 11, 11], .upper]
  weights := ![(7 / 99), (41 / 198), (4 / 9), (1 / 9), (61 / 99), (31 / 99), (5 / 66), (4 / 99), (7 / 99), (1 / 3), (95 / 396), (3 / 11), (123 / 44)]
  low := (64 / 189)
  high := (397 / 1170)

theorem ordinary113_verified : ordinary113.Verified ((16277 / 17160) : ℚ) := by
  decide +kernel

theorem ordinary113_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((64 / 189) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((397 / 1170) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary113_verified hl hr p).trans (by norm_num)

def ordinary114 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 9, 11], .window [0, 2, 8, 10], .window [0, 3, 7, 10], .window [0, 4, 5, 11], .window [0, 4, 7, 9], .window [1, 3, 7, 9], .window [1, 6, 6, 7], .window [2, 4, 5, 9], .window [3, 4, 5, 8], .window [1, 5, 9, 10, 10, 11, 11], .window [2, 3, 8, 11, 11, 11, 11], .window [3, 4, 6, 11, 11, 11, 11], .upper]
  weights := ![(9 / 176), (27 / 44), (9 / 88), (25 / 176), (7 / 176), (9 / 22), (79 / 176), (63 / 176), (63 / 176), (25 / 176), (5 / 176), (9 / 88), (123 / 44)]
  low := (397 / 1170)
  high := (55 / 162)

theorem ordinary114_verified : ordinary114.Verified ((205 / 216) : ℚ) := by
  decide +kernel

theorem ordinary114_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((397 / 1170) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((55 / 162) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary114_verified hl hr p).trans (by norm_num)

def ordinary115 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 0, 9, 11], .window [0, 2, 8, 10], .window [0, 3, 7, 10], .window [0, 4, 5, 11], .window [0, 4, 7, 9], .window [1, 3, 7, 9], .window [1, 6, 6, 7], .window [2, 4, 5, 9], .window [3, 4, 5, 8], .window [1, 5, 9, 10, 10, 11, 11], .window [2, 3, 8, 11, 11, 11, 11], .window [3, 4, 6, 11, 11, 11, 11], .upper]
  weights := ![(9 / 176), (27 / 44), (9 / 88), (25 / 176), (7 / 176), (9 / 22), (79 / 176), (63 / 176), (63 / 176), (25 / 176), (5 / 176), (9 / 88), (123 / 44)]
  low := (55 / 162)
  high := (101 / 297)

theorem ordinary115_verified : ordinary115.Verified ((4141 / 4356) : ℚ) := by
  decide +kernel

theorem ordinary115_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((55 / 162) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 297) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary115_verified hl hr p).trans (by norm_num)

def ordinary116 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 2, 6], .window [0, 4, 4], .window [0, 3, 7, 10], .window [1, 2, 7, 10], .window [1, 3, 8, 8], .window [5, 5, 5, 5], .window [0, 2, 10, 10, 10], .window [1, 2, 7, 11, 11], .window [1, 4, 9, 9, 9], .window [2, 5, 8, 8, 9], .window [3, 6, 6, 6, 11], .window [4, 4, 4, 10, 10], .upper]
  weights := ![(1 / 9), (61 / 189), (179 / 378), (11 / 63), (29 / 126), (23 / 126), (5 / 54), (19 / 54), (46 / 189), (17 / 63), (8 / 27), (1 / 27), (39 / 14)]
  low := (101 / 297)
  high := (46 / 135)

theorem ordinary116_verified : ordinary116.Verified ((299 / 315) : ℚ) := by
  decide +kernel

theorem ordinary116_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((101 / 297) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 135) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary116_verified hl hr p).trans (by norm_num)

def ordinary117 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 4, 4], .window [0, 2, 7, 11], .window [0, 6, 6, 8], .window [1, 2, 6, 11], .window [1, 3, 7, 9], .window [5, 5, 5, 5], .window [0, 2, 10, 10, 10], .window [2, 3, 6, 10, 11], .window [0, 1, 10, 11, 11, 11], .window [4, 4, 7, 7, 11, 11], .window [4, 4, 9, 9, 9, 9], .window [4, 8, 8, 8, 8, 8], .upper]
  weights := ![(691 / 2282), (249 / 1141), (71 / 326), (297 / 1141), (794 / 1141), (1 / 4), (248 / 1141), (347 / 1141), (50 / 1141), (7 / 163), (347 / 4564), (51 / 326), (39 / 14)]
  low := (46 / 135)
  high := (175 / 513)

theorem ordinary117_verified : ordinary117.Verified ((325 / 342) : ℚ) := by
  decide +kernel

theorem ordinary117_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((46 / 135) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 513) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary117_verified hl hr p).trans (by norm_num)

def ordinary118 : OrdinaryCertificate 13 12 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [1, 2, 5], .window [1, 5, 5, 9], .window [2, 3, 5, 10], .window [2, 4, 5, 9], .window [3, 4, 6, 7], .window [0, 0, 10, 11, 11], .window [0, 8, 8, 8, 8], .window [3, 4, 6, 9, 10], .window [4, 5, 6, 7, 10], .window [2, 2, 7, 11, 11, 11], .endpointHigh 11 27]
  weights := ![(349 / 618), (109 / 1236), (67 / 309), (45 / 206), (107 / 618), (109 / 1236), (55 / 412), (5 / 103), (1 / 4), (857 / 1236), (35 / 412), (67 / 309), (26 / 103)]
  low := (175 / 513)
  high := (83 / 243)

theorem ordinary118_verified : ordinary118.Verified ((7930 / 8343) : ℚ) := by
  decide +kernel

theorem ordinary118_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((175 / 513) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 243) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary118_verified hl hr p).trans (by norm_num)

def ordinary119 : OrdinaryCertificate 11 12 where
  rows := ![.window [0, 0, 8], .window [1, 2, 5], .window [2, 2, 4], .window [1, 5, 7, 7], .window [2, 2, 6, 10], .window [3, 3, 5, 9], .window [3, 5, 6, 6], .window [3, 4, 6, 9, 10], .window [1, 8, 8, 8, 9, 10], .endpointHigh 11 27, .lower]
  weights := ![(1 / 2), (1 / 3), (1 / 4), (1 / 2), (1 / 12), (1 / 12), (1 / 12), (3 / 4), (1 / 6), 1, (33 / 4)]
  low := (83 / 243)
  high := (277 / 810)

theorem ordinary119_verified : ordinary119.Verified ((307 / 324) : ℚ) := by
  decide +kernel

theorem ordinary119_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((83 / 243) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((277 / 810) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary119_verified hl hr p).trans (by norm_num)

def ordinary120 : OrdinaryCertificate 12 12 where
  rows := ![.window [0, 4, 4], .window [2, 3, 3], .window [0, 0, 10, 10], .window [1, 1, 8, 10], .window [1, 2, 8, 9], .window [1, 6, 6, 7], .window [5, 5, 5, 5], .window [3, 4, 6, 9, 10], .window [4, 6, 7, 7, 8], .window [3, 7, 7, 9, 9, 9], .span 11, .endpointLow 11 27]
  weights := ![(1 / 4), (3 / 8), (3 / 8), (1 / 16), (5 / 8), (1 / 4), (1 / 4), (3 / 16), (5 / 16), (1 / 16), (7 / 44), (37 / 44)]
  low := (277 / 810)
  high := (37 / 108)

theorem ordinary120_verified : ordinary120.Verified ((3367 / 3564) : ℚ) := by
  decide +kernel

theorem ordinary120_upper {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((277 / 810) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary120_verified hl hr p).trans (by norm_num)

def ordinaryLayer12Grid : OrdinaryGrid 28 12 where
  boundary := ![(37 / 117), (143 / 450), (43 / 135), (175 / 549), (23 / 72), (101 / 315), (29 / 90), (32 / 99), (35 / 108), (46 / 141), (323 / 990), (53 / 162), (175 / 531), (683 / 2070), (101 / 306), (1 / 3), (313 / 936), (461 / 1377), (175 / 522), (757 / 2250), (64 / 189), (397 / 1170), (55 / 162), (101 / 297), (46 / 135), (175 / 513), (83 / 243), (277 / 810), (37 / 108)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary093_upper hl hr p
    · exact ordinary094_upper hl hr p
    · exact ordinary095_upper hl hr p
    · exact ordinary096_upper hl hr p
    · exact ordinary097_upper hl hr p
    · exact ordinary098_upper hl hr p
    · exact ordinary099_upper hl hr p
    · exact ordinary100_upper hl hr p
    · exact ordinary101_upper hl hr p
    · exact ordinary102_upper hl hr p
    · exact ordinary103_upper hl hr p
    · exact ordinary104_upper hl hr p
    · exact ordinary105_upper hl hr p
    · exact ordinary106_upper hl hr p
    · exact ordinary107_upper hl hr p
    · exact ordinary108_upper hl hr p
    · exact ordinary109_upper hl hr p
    · exact ordinary110_upper hl hr p
    · exact ordinary111_upper hl hr p
    · exact ordinary112_upper hl hr p
    · exact ordinary113_upper hl hr p
    · exact ordinary114_upper hl hr p
    · exact ordinary115_upper hl hr p
    · exact ordinary116_upper hl hr p
    · exact ordinary117_upper hl hr p
    · exact ordinary118_upper hl hr p
    · exact ordinary119_upper hl hr p
    · exact ordinary120_upper hl hr p


theorem ordinaryLayer12_bound {β : ℝ} {x : Fin 12 → ℝ}
    (hl : (((37 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer12Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
