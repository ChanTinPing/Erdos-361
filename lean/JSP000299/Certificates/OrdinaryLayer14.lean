import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary151 : OrdinaryCertificate 14 14 where
  rows := ![.window [1, 3, 6], .window [1, 4, 5], .window [0, 1, 11, 13], .window [0, 4, 9, 12], .window [0, 4, 10, 11], .window [0, 5, 10, 10], .window [1, 7, 7, 10], .window [2, 3, 7, 13], .window [2, 6, 8, 9], .window [2, 6, 8, 12, 12], .window [5, 5, 6, 11, 13], .window [8, 8, 8, 8, 8], .window [5, 9, 9, 11, 11, 12, 13], .upper]
  weights := ![(3 / 7), (2 / 7), (1 / 14), (5 / 14), (5 / 14), (3 / 14), (3 / 14), (4 / 7), (3 / 14), (3 / 14), (1 / 7), (4 / 35), (3 / 14), (17 / 5)]
  low := (37 / 135)
  high := (683 / 2484)

theorem ordinary151_verified : ordinary151.Verified ((11611 / 12420) : ℚ) := by
  decide +kernel

theorem ordinary151_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((37 / 135) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((683 / 2484) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary151_verified hl hr p).trans (by norm_num)

def ordinary152 : OrdinaryCertificate 14 14 where
  rows := ![.window [1, 3, 6], .window [1, 4, 5], .window [0, 1, 11, 13], .window [0, 4, 9, 12], .window [0, 4, 10, 11], .window [0, 5, 10, 10], .window [1, 7, 7, 10], .window [2, 3, 7, 13], .window [2, 6, 8, 9], .window [2, 6, 8, 12, 12], .window [5, 5, 6, 11, 13], .window [8, 8, 8, 8, 8], .window [5, 9, 9, 11, 11, 12, 13], .upper]
  weights := ![(3 / 7), (2 / 7), (1 / 14), (5 / 14), (5 / 14), (3 / 14), (3 / 14), (4 / 7), (3 / 14), (3 / 14), (1 / 7), (4 / 35), (3 / 14), (17 / 5)]
  low := (683 / 2484)
  high := (5 / 18)

theorem ordinary152_verified : ordinary152.Verified ((17 / 18) : ℚ) := by
  decide +kernel

theorem ordinary152_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((683 / 2484) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((5 / 18) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary152_verified hl hr p).trans (by norm_num)

def ordinary153 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 3, 7], .window [0, 4, 6], .window [1, 2, 7], .window [1, 3, 6], .window [1, 4, 5], .window [2, 3, 5], .window [4, 9, 10, 10, 11, 12, 13], .window [5, 7, 8, 11, 12, 13, 13], .window [7, 7, 8, 10, 12, 12, 13], .window [7, 8, 8, 10, 10, 13, 13], .window [7, 8, 10, 10, 11, 11, 12], .window [8, 8, 8, 8, 11, 13, 13], .window [9, 9, 9, 9, 9, 12, 12], .upper]
  weights := ![(215 / 822), (31 / 822), (96 / 137), (277 / 822), (41 / 137), (14 / 137), (545 / 822), (27 / 137), (193 / 822), (8 / 137), (16 / 411), (193 / 822), (27 / 274), (89 / 822), (462 / 137)]
  low := (5 / 18)
  high := (46 / 165)

theorem ordinary153_verified : ordinary153.Verified ((644 / 685) : ℚ) := by
  decide +kernel

theorem ordinary153_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((5 / 18) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 165) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary153_verified hl hr p).trans (by norm_num)

def ordinary154 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 4, 6], .window [1, 3, 6], .window [1, 4, 5], .window [2, 3, 5], .window [1, 8, 9, 10, 13, 13], .window [1, 8, 10, 11, 12, 12], .window [2, 9, 9, 11, 11, 12], .window [4, 7, 10, 10, 11, 12], .window [5, 7, 7, 9, 13, 13], .window [6, 7, 7, 9, 12, 13], .window [6, 7, 7, 10, 11, 13], .window [7, 7, 8, 8, 11, 13], .window [9, 9, 9, 9, 9, 9], .upper]
  weights := ![(72 / 289), (217 / 289), (35 / 289), (1 / 17), (254 / 289), (77 / 289), (88 / 289), (35 / 289), (55 / 289), (18 / 289), (23 / 289), (14 / 289), (62 / 289), (29 / 1734), (343 / 102)]
  low := (46 / 165)
  high := (83 / 297)

theorem ordinary154_verified : ordinary154.Verified ((28469 / 30294) : ℚ) := by
  decide +kernel

theorem ordinary154_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((46 / 165) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 297) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary154_verified hl hr p).trans (by norm_num)

def ordinary155 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 4, 6], .window [1, 2, 7], .window [1, 3, 6], .window [2, 3, 5], .window [0, 7, 9, 12, 13, 13], .window [4, 4, 7, 13, 13, 13], .window [4, 4, 9, 11, 13, 13], .window [4, 4, 10, 12, 12, 12], .window [4, 6, 8, 10, 13, 13], .window [4, 7, 10, 10, 11, 12], .window [5, 7, 7, 11, 11, 13], .window [6, 6, 8, 11, 11, 12], .window [6, 7, 8, 8, 12, 13], .upper]
  weights := ![(44 / 51), (13 / 102), (7 / 102), (7 / 102), (95 / 102), (1 / 102), (1 / 102), (13 / 102), (1 / 51), (7 / 51), (43 / 102), (7 / 102), (8 / 51), (6 / 17), (343 / 102)]
  low := (83 / 297)
  high := (757 / 2700)

theorem ordinary155_verified : ordinary155.Verified ((259651 / 275400) : ℚ) := by
  decide +kernel

theorem ordinary155_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((83 / 297) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((757 / 2700) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary155_verified hl hr p).trans (by norm_num)

def ordinary156 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 4, 6], .window [1, 2, 7], .window [1, 3, 6], .window [2, 3, 5], .window [0, 7, 9, 12, 13, 13], .window [4, 4, 7, 13, 13, 13], .window [4, 4, 9, 11, 13, 13], .window [4, 4, 10, 12, 12, 12], .window [4, 6, 8, 10, 13, 13], .window [4, 7, 10, 10, 11, 12], .window [5, 7, 7, 11, 11, 13], .window [6, 6, 8, 11, 11, 12], .window [6, 7, 8, 8, 12, 13], .upper]
  weights := ![(44 / 51), (13 / 102), (7 / 102), (7 / 102), (95 / 102), (1 / 102), (1 / 102), (13 / 102), (1 / 51), (7 / 51), (43 / 102), (7 / 102), (8 / 51), (6 / 17), (343 / 102)]
  low := (757 / 2700)
  high := (101 / 360)

theorem ordinary156_verified : ordinary156.Verified ((34643 / 36720) : ℚ) := by
  decide +kernel

theorem ordinary156_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((757 / 2700) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 360) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary156_verified hl hr p).trans (by norm_num)

def ordinary157 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 4, 6], .window [2, 3, 5], .window [2, 4, 4], .window [1, 5, 7, 13, 13], .window [1, 7, 10, 10, 11], .window [2, 5, 8, 12, 12], .window [2, 6, 6, 12, 13], .window [2, 6, 10, 10, 11], .window [3, 4, 8, 11, 13], .window [3, 4, 10, 10, 12], .window [3, 7, 8, 8, 13], .window [5, 6, 6, 10, 12], .window [5, 7, 7, 9, 11], .upper]
  weights := ![(675 / 938), (263 / 938), (131 / 469), (37 / 469), (48 / 469), (167 / 938), (37 / 134), (108 / 469), (127 / 938), (381 / 938), (73 / 469), (149 / 938), (29 / 469), (263 / 938), (224 / 67)]
  low := (101 / 360)
  high := (175 / 621)

theorem ordinary157_verified : ordinary157.Verified ((39200 / 41607) : ℚ) := by
  decide +kernel

theorem ordinary157_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((101 / 360) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 621) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary157_verified hl hr p).trans (by norm_num)

def ordinary158 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 4, 6], .window [1, 2, 7], .window [2, 3, 5], .window [0, 5, 8, 13, 13], .window [0, 8, 9, 10, 12], .window [1, 6, 9, 10, 13], .window [1, 7, 9, 11, 11], .window [1, 8, 8, 10, 12], .window [3, 5, 7, 12, 12], .window [5, 5, 7, 10, 12], .window [2, 5, 11, 12, 12, 13, 13], .window [3, 8, 10, 10, 11, 13, 13], .window [4, 8, 9, 10, 11, 13, 13], .window [6, 8, 8, 9, 11, 13, 13], .upper]
  weights := ![(3318 / 4355), (1631 / 4355), (2701 / 4355), (66 / 4355), (971 / 4355), (753 / 4355), (262 / 871), (661 / 4355), (1263 / 4355), (151 / 4355), (23 / 4355), (391 / 4355), (1037 / 4355), (284 / 4355), (224 / 67)]
  low := (175 / 621)
  high := (397 / 1404)

theorem ordinary158_verified : ordinary158.Verified ((22232 / 23517) : ℚ) := by
  decide +kernel

theorem ordinary158_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((175 / 621) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((397 / 1404) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary158_verified hl hr p).trans (by norm_num)

def ordinary159 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 4, 6], .window [1, 2, 7], .window [2, 3, 5], .window [0, 5, 8, 13, 13], .window [0, 8, 9, 10, 12], .window [1, 6, 9, 10, 13], .window [1, 7, 9, 11, 11], .window [1, 8, 8, 10, 12], .window [3, 5, 7, 12, 12], .window [5, 5, 7, 10, 12], .window [2, 5, 11, 12, 12, 13, 13], .window [3, 8, 10, 10, 11, 13, 13], .window [4, 8, 9, 10, 11, 13, 13], .window [6, 8, 8, 9, 11, 13, 13], .upper]
  weights := ![(3318 / 4355), (1631 / 4355), (2701 / 4355), (66 / 4355), (971 / 4355), (753 / 4355), (262 / 871), (661 / 4355), (1263 / 4355), (151 / 4355), (23 / 4355), (391 / 4355), (1037 / 4355), (284 / 4355), (224 / 67)]
  low := (397 / 1404)
  high := (23 / 81)

theorem ordinary159_verified : ordinary159.Verified ((5152 / 5427) : ℚ) := by
  decide +kernel

theorem ordinary159_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((397 / 1404) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary159_verified hl hr p).trans (by norm_num)

def ordinary160 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 2, 8], .window [1, 2, 7], .window [1, 3, 6], .window [2, 4, 4], .window [0, 5, 10, 12, 13, 13], .window [3, 7, 9, 10, 12, 12], .window [4, 5, 9, 11, 11, 13], .window [4, 5, 9, 11, 12, 12], .window [4, 7, 7, 10, 12, 13], .window [4, 8, 9, 10, 10, 12], .window [5, 7, 7, 8, 13, 13], .window [5, 7, 7, 9, 12, 13], .window [5, 7, 9, 10, 11, 11], .window [6, 7, 7, 10, 10, 13], .upper]
  weights := ![(157 / 198), (2 / 99), (97 / 99), (37 / 198), (41 / 198), (2 / 99), (7 / 33), (1 / 9), (7 / 66), (13 / 66), (1 / 99), (5 / 22), (23 / 99), (2 / 99), (329 / 99)]
  low := (23 / 81)
  high := (535 / 1881)

theorem ordinary160_verified : ordinary160.Verified ((176015 / 186219) : ℚ) := by
  decide +kernel

theorem ordinary160_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((23 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((535 / 1881) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary160_verified hl hr p).trans (by norm_num)

def ordinary161 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 2, 8], .window [1, 2, 7], .window [1, 3, 6], .window [2, 4, 4], .window [0, 5, 10, 12, 13, 13], .window [3, 7, 9, 10, 12, 12], .window [4, 5, 9, 11, 11, 13], .window [4, 5, 9, 11, 12, 12], .window [4, 7, 7, 10, 12, 13], .window [4, 8, 9, 10, 10, 12], .window [5, 7, 7, 8, 13, 13], .window [5, 7, 7, 9, 12, 13], .window [5, 7, 9, 10, 11, 11], .window [6, 7, 7, 10, 10, 13], .upper]
  weights := ![(157 / 198), (2 / 99), (97 / 99), (37 / 198), (41 / 198), (2 / 99), (7 / 33), (1 / 9), (7 / 66), (13 / 66), (1 / 99), (5 / 22), (23 / 99), (2 / 99), (329 / 99)]
  low := (535 / 1881)
  high := (64 / 225)

theorem ordinary161_verified : ordinary161.Verified ((21056 / 22275) : ℚ) := by
  decide +kernel

theorem ordinary161_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((535 / 1881) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 225) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary161_verified hl hr p).trans (by norm_num)

def ordinary162 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 10, 13], .window [0, 1, 11, 12], .window [0, 2, 9, 13], .window [0, 4, 10, 10], .window [1, 5, 8, 10], .window [1, 7, 7, 9], .window [2, 3, 7, 12], .window [2, 3, 9, 10], .window [2, 4, 7, 11], .window [3, 5, 5, 11], .window [4, 4, 8, 8], .window [6, 6, 6, 6], .window [4, 7, 8, 9, 12, 13], .window [8, 8, 8, 8, 8, 13], .upper]
  weights := ![(241 / 612), (223 / 612), (7 / 36), (29 / 612), (26 / 153), (11 / 153), (149 / 612), (209 / 612), (15 / 68), (127 / 306), (26 / 153), (1 / 4), (20 / 51), (1 / 51), (56 / 17)]
  low := (64 / 225)
  high := (277 / 972)

theorem ordinary162_verified : ordinary162.Verified ((3878 / 4131) : ℚ) := by
  decide +kernel

theorem ordinary162_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((64 / 225) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((277 / 972) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary162_verified hl hr p).trans (by norm_num)

def ordinary163 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 10, 13], .window [0, 1, 11, 12], .window [0, 2, 9, 13], .window [0, 4, 10, 10], .window [1, 5, 8, 10], .window [1, 7, 7, 9], .window [2, 3, 7, 12], .window [2, 3, 9, 10], .window [2, 4, 7, 11], .window [3, 5, 5, 11], .window [4, 4, 8, 8], .window [6, 6, 6, 6], .window [4, 7, 8, 9, 12, 13], .window [8, 8, 8, 8, 8, 13], .upper]
  weights := ![(241 / 612), (223 / 612), (7 / 36), (29 / 612), (26 / 153), (11 / 153), (149 / 612), (209 / 612), (15 / 68), (127 / 306), (26 / 153), (1 / 4), (20 / 51), (1 / 51), (56 / 17)]
  low := (277 / 972)
  high := (175 / 612)

theorem ordinary163_verified : ordinary163.Verified ((2450 / 2601) : ℚ) := by
  decide +kernel

theorem ordinary163_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((277 / 972) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 612) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary163_verified hl hr p).trans (by norm_num)

def ordinary164 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 11, 13], .window [0, 3, 8, 13], .window [0, 4, 10, 10], .window [1, 1, 10, 12], .window [1, 2, 9, 12], .window [2, 3, 8, 11], .window [2, 5, 7, 10], .window [2, 7, 7, 8], .window [3, 6, 6, 9], .window [3, 7, 7, 7], .window [4, 5, 6, 9], .window [1, 7, 10, 10, 13, 13, 13], .window [3, 4, 12, 12, 12, 12, 12], .window [5, 8, 8, 10, 12, 12, 12], .upper]
  weights := ![(2 / 5), (51 / 400), (29 / 400), (229 / 600), (19 / 240), (3 / 5), (73 / 600), (239 / 1200), (19 / 240), (43 / 400), (101 / 120), (63 / 400), (103 / 1200), (11 / 300), (329 / 100)]
  low := (175 / 612)
  high := (43 / 150)

theorem ordinary164_verified : ordinary164.Verified ((14147 / 15000) : ℚ) := by
  decide +kernel

theorem ordinary164_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((175 / 612) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 150) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary164_verified hl hr p).trans (by norm_num)

def ordinary165 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 11, 13], .window [0, 3, 8, 13], .window [0, 4, 10, 10], .window [1, 1, 10, 12], .window [1, 2, 9, 12], .window [2, 3, 8, 11], .window [2, 5, 7, 10], .window [2, 7, 7, 8], .window [3, 6, 6, 9], .window [3, 7, 7, 7], .window [4, 5, 6, 9], .window [1, 7, 10, 10, 13, 13, 13], .window [3, 4, 12, 12, 12, 12, 12], .window [5, 8, 8, 10, 12, 12, 12], .upper]
  weights := ![(2 / 5), (51 / 400), (29 / 400), (229 / 600), (19 / 240), (3 / 5), (73 / 600), (239 / 1200), (19 / 240), (43 / 400), (101 / 120), (63 / 400), (103 / 1200), (11 / 300), (329 / 100)]
  low := (43 / 150)
  high := (31 / 108)

theorem ordinary165_verified : ordinary165.Verified ((10199 / 10800) : ℚ) := by
  decide +kernel

theorem ordinary165_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((43 / 150) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((31 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary165_verified hl hr p).trans (by norm_num)

def ordinary166 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 11, 12], .window [0, 3, 9, 12], .window [0, 5, 9, 10], .window [0, 7, 7, 10], .window [1, 3, 9, 11], .window [1, 4, 9, 10], .window [1, 6, 8, 9], .window [2, 4, 5, 13], .window [2, 4, 6, 12], .window [2, 5, 5, 12], .window [3, 6, 7, 8], .window [0, 10, 10, 10, 11, 13, 13], .window [5, 6, 10, 11, 11, 11, 13], .window [8, 8, 9, 10, 10, 10, 12], .upper]
  weights := ![(279 / 700), (179 / 700), (3 / 175), (46 / 175), (27 / 100), (2 / 35), (48 / 175), (39 / 50), (57 / 350), (2 / 35), (83 / 175), (23 / 350), (31 / 350), (22 / 175), (329 / 100)]
  low := (31 / 108)
  high := (101 / 351)

theorem ordinary166_verified : ordinary166.Verified ((33229 / 35100) : ℚ) := by
  decide +kernel

theorem ordinary166_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((31 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 351) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary166_verified hl hr p).trans (by norm_num)

def ordinary167 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 10], .window [0, 1, 9], .window [2, 2, 6], .window [1, 1, 11, 11], .window [1, 2, 9, 12], .window [3, 5, 6, 10], .window [3, 7, 7, 7], .window [5, 5, 7, 7], .window [0, 5, 7, 13, 13], .window [2, 6, 7, 10, 13], .window [3, 3, 9, 10, 13], .window [3, 8, 8, 8, 11], .window [4, 4, 4, 13, 13], .window [4, 5, 6, 11, 12], .upper]
  weights := ![(27 / 80), (31 / 120), (19 / 240), (49 / 480), (43 / 80), (37 / 240), (5 / 48), (19 / 120), (1 / 15), (73 / 240), (49 / 240), (1 / 3), (43 / 240), (37 / 80), (105 / 32)]
  low := (101 / 351)
  high := (13 / 45)

theorem ordinary167_verified : ordinary167.Verified ((91 / 96) : ℚ) := by
  decide +kernel

theorem ordinary167_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((101 / 351) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((13 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary167_verified hl hr p).trans (by norm_num)

def ordinary168 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 10], .window [1, 3, 6], .window [0, 3, 8, 13], .window [0, 6, 8, 10], .window [0, 6, 9, 9], .window [1, 1, 11, 11], .window [1, 3, 10, 10], .window [1, 4, 7, 12], .window [2, 7, 7, 8], .window [3, 4, 8, 9], .window [5, 5, 7, 7], .window [0, 1, 11, 13, 13], .window [2, 2, 9, 12, 13], .window [4, 5, 6, 11, 12], .upper]
  weights := ![(11 / 80), (21 / 160), (13 / 80), (9 / 40), (9 / 80), (39 / 320), (51 / 160), (13 / 160), (9 / 40), (31 / 80), (15 / 64), (9 / 40), (31 / 80), (17 / 32), (105 / 32)]
  low := (13 / 45)
  high := (905 / 3132)

theorem ordinary168_verified : ordinary168.Verified ((31675 / 33408) : ℚ) := by
  decide +kernel

theorem ordinary168_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((13 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((905 / 3132) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary168_verified hl hr p).trans (by norm_num)

def ordinary169 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 11, 13], .window [0, 5, 7, 12], .window [1, 2, 10, 11], .window [1, 4, 8, 11], .window [2, 3, 9, 10], .window [5, 6, 6, 7], .window [0, 4, 10, 12, 12], .window [0, 7, 9, 11, 11], .window [1, 2, 11, 12, 12], .window [1, 4, 7, 13, 13], .window [1, 6, 9, 9, 13], .window [3, 5, 6, 11, 13], .window [3, 6, 8, 8, 13], .window [4, 5, 8, 8, 13], .upper]
  weights := ![(169 / 800), (87 / 200), (3 / 80), (107 / 200), (657 / 800), (293 / 800), (113 / 800), (1 / 800), (113 / 800), (79 / 400), (71 / 800), (29 / 400), (17 / 160), (101 / 800), (105 / 32)]
  low := (905 / 3132)
  high := (46 / 159)

theorem ordinary169_verified : ordinary169.Verified ((805 / 848) : ℚ) := by
  decide +kernel

theorem ordinary169_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((905 / 3132) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 159) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary169_verified hl hr p).trans (by norm_num)

def ordinary170 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 0, 10], .window [0, 1, 9], .window [1, 3, 10, 10], .window [2, 2, 8, 12], .window [2, 3, 8, 11], .window [2, 6, 7, 9], .window [3, 3, 5, 13], .window [4, 4, 7, 9], .window [0, 0, 12, 13, 13], .window [0, 5, 7, 13, 13], .window [1, 1, 10, 13, 13], .window [4, 5, 6, 11, 12], .window [7, 7, 8, 8, 8], .window [3, 9, 9, 9, 9, 13], .upper]
  weights := ![(5 / 64), (25 / 64), (79 / 192), (89 / 480), (151 / 480), (151 / 480), (23 / 192), (151 / 960), (31 / 240), (187 / 960), (19 / 192), (329 / 480), (1 / 6), (11 / 320), (105 / 32)]
  low := (46 / 159)
  high := (175 / 603)

theorem ordinary170_verified : ordinary170.Verified ((6125 / 6432) : ℚ) := by
  decide +kernel

theorem ordinary170_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((46 / 159) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 603) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary170_verified hl hr p).trans (by norm_num)

def ordinary171 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 5, 5], .window [1, 2, 7], .window [0, 3, 8, 13], .window [0, 3, 9, 12], .window [0, 8, 8, 10, 12], .window [0, 8, 9, 10, 11], .window [3, 3, 7, 12, 13], .window [3, 6, 9, 10, 10], .window [4, 4, 10, 10, 10], .window [4, 5, 6, 11, 12], .window [3, 8, 9, 10, 11, 11], .window [1, 8, 10, 10, 11, 13, 13], .window [2, 8, 10, 11, 11, 11, 13], .window [4, 9, 9, 9, 9, 13, 13], .upper]
  weights := ![(451 / 3584), (3457 / 3584), (129 / 224), (157 / 1792), (461 / 3584), (21 / 256), (127 / 3584), (451 / 1792), (99 / 1792), (1341 / 1792), (25 / 1792), (127 / 3584), (127 / 3584), (253 / 1792), (105 / 32)]
  low := (175 / 603)
  high := (157 / 540)

theorem ordinary171_verified : ordinary171.Verified ((1099 / 1152) : ℚ) := by
  decide +kernel

theorem ordinary171_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((175 / 603) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((157 / 540) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary171_verified hl hr p).trans (by norm_num)

def ordinary172 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 2, 8], .window [0, 2, 10, 12], .window [0, 5, 9, 10], .window [1, 6, 6, 11], .window [1, 7, 7, 9], .window [1, 7, 8, 8], .window [2, 3, 9, 10], .window [3, 4, 5, 12], .window [4, 4, 7, 9], .window [0, 1, 11, 13, 13], .window [1, 2, 11, 11, 13], .window [5, 6, 7, 7, 13], .window [2, 5, 9, 10, 13, 13], .window [0, 6, 11, 11, 12, 13, 13], .upper]
  weights := ![(89 / 528), (271 / 1056), (85 / 352), (117 / 352), (3 / 88), (439 / 1056), (235 / 528), (293 / 528), (235 / 1056), (51 / 352), (7 / 96), (155 / 1056), (5 / 88), (199 / 1056), (105 / 32)]
  low := (157 / 540)
  high := (55 / 189)

theorem ordinary172_verified : ordinary172.Verified ((275 / 288) : ℚ) := by
  decide +kernel

theorem ordinary172_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((157 / 540) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((55 / 189) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary172_verified hl hr p).trans (by norm_num)

def ordinary173 : OrdinaryCertificate 15 14 where
  rows := ![.window [1, 2, 7], .window [1, 4, 5], .window [2, 3, 5], .window [0, 0, 11, 13], .window [0, 4, 8, 12], .window [2, 5, 6, 11], .window [3, 4, 6, 11], .window [3, 6, 7, 8], .window [0, 7, 9, 10, 12], .window [0, 8, 9, 10, 11], .window [1, 6, 9, 10, 12], .window [6, 6, 9, 9, 9, 13], .window [0, 10, 10, 10, 10, 13, 13], .window [3, 8, 9, 10, 11, 12, 13], .endpointHigh 13 31]
  weights := ![(2853 / 5977), (2853 / 5977), (1289 / 5977), (829 / 5977), (2099 / 5977), (1835 / 5977), (1025 / 5977), (1590 / 5977), (1534 / 5977), (5 / 139), (271 / 5977), (628 / 5977), (471 / 5977), (2073 / 5977), (35 / 139)]
  low := (55 / 189)
  high := (979 / 3348)

theorem ordinary173_verified : ordinary173.Verified ((37205 / 38781) : ℚ) := by
  decide +kernel

theorem ordinary173_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((55 / 189) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((979 / 3348) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary173_verified hl hr p).trans (by norm_num)

def ordinary174 : OrdinaryCertificate 15 14 where
  rows := ![.window [0, 1, 9], .window [0, 2, 8], .window [0, 4, 9, 11], .window [0, 6, 6, 12], .window [0, 6, 8, 10], .window [1, 2, 10, 11], .window [1, 3, 9, 11], .window [2, 3, 7, 12], .window [3, 4, 8, 9], .window [3, 5, 6, 10], .window [4, 5, 7, 8], .window [0, 4, 10, 12, 12], .window [2, 5, 9, 10, 12], .endpointLow 13 31, .upper]
  weights := ![(1 / 6), (1 / 12), (1 / 6), (1 / 3), (1 / 6), (5 / 12), (5 / 12), (1 / 3), (1 / 12), (1 / 6), (2 / 3), (1 / 12), (1 / 6), 1, (9 / 4)]
  low := (979 / 3348)
  high := (29 / 99)

theorem ordinary174_verified : ordinary174.Verified ((3929 / 4092) : ℚ) := by
  decide +kernel

theorem ordinary174_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((979 / 3348) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary174_verified hl hr p).trans (by norm_num)

def ordinary175 : OrdinaryCertificate 11 14 where
  rows := ![.window [0, 0, 10], .window [1, 4, 5], .window [0, 7, 8, 9], .window [2, 3, 7, 12], .window [6, 6, 6, 6], .window [2, 7, 8, 10, 11], .window [2, 9, 9, 9, 9], .window [3, 6, 8, 9, 12], .window [2, 10, 10, 11, 11, 11, 11], .span 13, .endpointLow 13 31]
  weights := ![(3 / 8), 1, (1 / 4), (1 / 2), (1 / 8), (1 / 4), (1 / 16), (1 / 2), (3 / 16), (9 / 52), (43 / 52)]
  low := (29 / 99)
  high := (37 / 126)

theorem ordinary175_verified : ordinary175.Verified ((4645 / 4836) : ℚ) := by
  decide +kernel

theorem ordinary175_upper {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((29 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 126) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary175_verified hl hr p).trans (by norm_num)

def ordinaryLayer14Grid : OrdinaryGrid 25 14 where
  boundary := ![(37 / 135), (683 / 2484), (5 / 18), (46 / 165), (83 / 297), (757 / 2700), (101 / 360), (175 / 621), (397 / 1404), (23 / 81), (535 / 1881), (64 / 225), (277 / 972), (175 / 612), (43 / 150), (31 / 108), (101 / 351), (13 / 45), (905 / 3132), (46 / 159), (175 / 603), (157 / 540), (55 / 189), (979 / 3348), (29 / 99), (37 / 126)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary151_upper hl hr p
    · exact ordinary152_upper hl hr p
    · exact ordinary153_upper hl hr p
    · exact ordinary154_upper hl hr p
    · exact ordinary155_upper hl hr p
    · exact ordinary156_upper hl hr p
    · exact ordinary157_upper hl hr p
    · exact ordinary158_upper hl hr p
    · exact ordinary159_upper hl hr p
    · exact ordinary160_upper hl hr p
    · exact ordinary161_upper hl hr p
    · exact ordinary162_upper hl hr p
    · exact ordinary163_upper hl hr p
    · exact ordinary164_upper hl hr p
    · exact ordinary165_upper hl hr p
    · exact ordinary166_upper hl hr p
    · exact ordinary167_upper hl hr p
    · exact ordinary168_upper hl hr p
    · exact ordinary169_upper hl hr p
    · exact ordinary170_upper hl hr p
    · exact ordinary171_upper hl hr p
    · exact ordinary172_upper hl hr p
    · exact ordinary173_upper hl hr p
    · exact ordinary174_upper hl hr p
    · exact ordinary175_upper hl hr p


theorem ordinaryLayer14_bound {β : ℝ} {x : Fin 14 → ℝ}
    (hl : (((37 / 135) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 126) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer14Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
