import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary045 : OrdinaryCertificate 11 10 where
  rows := ![.window [1, 2, 5], .window [0, 2, 8, 9], .window [0, 3, 7, 9], .window [0, 4, 7, 8], .window [3, 4, 4, 8], .window [0, 5, 8, 8, 9], .window [1, 4, 7, 9, 9], .window [1, 6, 7, 8, 8], .window [6, 6, 6, 6, 6], .window [2, 6, 7, 8, 9, 9], .upper]
  weights := ![(17 / 19), (1 / 19), (12 / 19), (4 / 19), (7 / 19), (2 / 19), (1 / 19), (1 / 19), (17 / 95), (1 / 19), (13 / 5)]
  low := (37 / 99)
  high := (175 / 468)

theorem ordinary045_verified : ordinary045.Verified ((35 / 36) : ℚ) := by
  decide +kernel

theorem ordinary045_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((37 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 468) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary045_verified hl hr p).trans (by norm_num)

def ordinary046 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [0, 3, 5], .window [0, 4, 4], .window [1, 2, 5], .window [1, 3, 4], .window [2, 2, 4], .window [4, 6, 7, 8, 8, 9, 9], .window [6, 6, 7, 7, 7, 9, 9], .window [6, 6, 7, 7, 8, 8, 9], .upper]
  weights := ![(16 / 97), (45 / 194), (113 / 194), (2 / 97), (81 / 194), (81 / 194), (17 / 97), (71 / 194), (13 / 194), (13 / 97), (250 / 97)]
  low := (175 / 468)
  high := (46 / 123)

theorem ordinary046_verified : ordinary046.Verified ((11500 / 11931) : ℚ) := by
  decide +kernel

theorem ordinary046_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((175 / 468) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 123) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary046_verified hl hr p).trans (by norm_num)

def ordinary047 : OrdinaryCertificate 9 10 where
  rows := ![.window [0, 2, 6], .window [1, 3, 4], .window [1, 3, 9, 9, 9, 9], .window [1, 7, 7, 8, 8, 9], .window [3, 5, 7, 8, 8, 9], .window [4, 4, 7, 8, 8, 9], .window [5, 5, 5, 8, 8, 9], .window [5, 7, 7, 7, 7, 7], .upper]
  weights := ![1, (29 / 36), (1 / 8), (5 / 72), (5 / 72), (7 / 72), (19 / 72), (5 / 36), (185 / 72)]
  low := (46 / 123)
  high := (101 / 270)

theorem ordinary047_verified : ordinary047.Verified ((3737 / 3888) : ℚ) := by
  decide +kernel

theorem ordinary047_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((46 / 123) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 270) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary047_verified hl hr p).trans (by norm_num)

def ordinary048 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 2, 6], .window [0, 3, 5], .window [1, 2, 5], .window [2, 3, 3], .window [0, 3, 8, 9, 9], .window [0, 6, 7, 8, 8], .window [1, 4, 7, 8, 9], .window [3, 4, 6, 7, 9], .window [3, 4, 6, 8, 8], .window [4, 4, 5, 8, 8], .upper]
  weights := ![(37 / 94), (18 / 47), (53 / 94), (2 / 47), (7 / 94), (7 / 47), (41 / 94), (39 / 94), (2 / 47), (5 / 94), (120 / 47)]
  low := (101 / 270)
  high := (64 / 171)

theorem ordinary048_verified : ordinary048.Verified ((2560 / 2679) : ℚ) := by
  decide +kernel

theorem ordinary048_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((101 / 270) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 171) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary048_verified hl hr p).trans (by norm_num)

def ordinary049 : OrdinaryCertificate 6 10 where
  rows := ![.window [0, 3, 7, 8], .window [0, 4, 6, 8], .window [1, 2, 6, 9], .window [1, 3, 5, 9], .window [2, 4, 5, 7], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (5 / 2)]
  low := (64 / 171)
  high := (3 / 8)

theorem ordinary049_verified : ordinary049.Verified ((15 / 16) : ℚ) := by
  decide +kernel

theorem ordinary049_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((64 / 171) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((3 / 8) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary049_verified hl hr p).trans (by norm_num)

def ordinary050 : OrdinaryCertificate 9 10 where
  rows := ![.window [0, 1, 6], .window [1, 2, 4], .window [0, 3, 7, 8], .window [0, 5, 6, 7], .window [3, 4, 5, 6], .window [0, 3, 8, 9, 9], .window [2, 5, 5, 8, 9], .window [3, 6, 7, 7, 8, 9], .upper]
  weights := ![(1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (5 / 2)]
  low := (3 / 8)
  high := (461 / 1224)

theorem ordinary050_verified : ordinary050.Verified ((2305 / 2448) : ℚ) := by
  decide +kernel

theorem ordinary050_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((3 / 8) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1224) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary050_verified hl hr p).trans (by norm_num)

def ordinary051 : OrdinaryCertificate 8 10 where
  rows := ![.window [0, 1, 6], .window [1, 2, 4], .window [0, 3, 7, 8], .window [0, 5, 6, 7], .window [3, 3, 3, 9], .window [2, 5, 5, 8, 9], .window [4, 6, 7, 8, 8, 9, 9], .upper]
  weights := ![(1 / 4), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (1 / 4), (5 / 2)]
  low := (461 / 1224)
  high := (17 / 45)

theorem ordinary051_verified : ordinary051.Verified ((17 / 18) : ℚ) := by
  decide +kernel

theorem ordinary051_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((461 / 1224) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((17 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary051_verified hl hr p).trans (by norm_num)

def ordinary052 : OrdinaryCertificate 8 10 where
  rows := ![.window [0, 1, 6], .window [1, 2, 4], .window [0, 3, 7, 8], .window [0, 5, 6, 7], .window [3, 3, 3, 9], .window [2, 5, 5, 8, 9], .window [4, 6, 7, 8, 8, 9, 9], .upper]
  weights := ![(1 / 4), (3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (1 / 4), (5 / 2)]
  low := (17 / 45)
  high := (175 / 459)

theorem ordinary052_verified : ordinary052.Verified ((875 / 918) : ℚ) := by
  decide +kernel

theorem ordinary052_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((17 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 459) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary052_verified hl hr p).trans (by norm_num)

def ordinary053 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 2, 5], .window [0, 3, 4], .window [1, 1, 5], .window [1, 2, 4], .window [1, 3, 3], .window [3, 6, 7, 8, 8, 9, 9], .window [4, 5, 7, 8, 8, 9, 9], .window [5, 6, 6, 7, 8, 9, 9], .window [6, 6, 7, 7, 8, 8, 8], .window [6, 7, 7, 7, 7, 7, 9], .upper]
  weights := ![(366 / 707), (341 / 707), (17 / 101), (341 / 707), (128 / 707), (110 / 707), (25 / 707), (197 / 707), (80 / 707), (43 / 707), (250 / 101)]
  low := (175 / 459)
  high := (313 / 819)

theorem ordinary053_verified : ordinary053.Verified ((78250 / 82719) : ℚ) := by
  decide +kernel

theorem ordinary053_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((175 / 459) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 819) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary053_verified hl hr p).trans (by norm_num)

def ordinary054 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 2, 5], .window [0, 3, 4], .window [1, 1, 5], .window [1, 2, 4], .window [1, 3, 3], .window [3, 6, 7, 8, 8, 9, 9], .window [4, 5, 7, 8, 8, 9, 9], .window [5, 6, 6, 7, 8, 9, 9], .window [6, 6, 7, 7, 8, 8, 8], .window [6, 7, 7, 7, 7, 7, 9], .upper]
  weights := ![(366 / 707), (341 / 707), (17 / 101), (341 / 707), (128 / 707), (110 / 707), (25 / 707), (197 / 707), (80 / 707), (43 / 707), (250 / 101)]
  low := (313 / 819)
  high := (23 / 60)

theorem ordinary054_verified : ordinary054.Verified ((575 / 606) : ℚ) := by
  decide +kernel

theorem ordinary054_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((313 / 819) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 60) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary054_verified hl hr p).trans (by norm_num)

def ordinary055 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [1, 5, 7, 8, 9, 9], .window [2, 4, 7, 8, 9, 9], .window [3, 3, 8, 8, 8, 9], .window [3, 5, 6, 7, 9, 9], .window [3, 7, 7, 7, 7, 8], .window [5, 6, 6, 7, 7, 8], .upper]
  weights := ![(7 / 27), (10 / 27), (10 / 27), (3 / 5), (19 / 135), (4 / 135), (5 / 27), (32 / 135), (1 / 45), (34 / 135), (37 / 15)]
  low := (23 / 60)
  high := (83 / 216)

theorem ordinary055_verified : ordinary055.Verified ((3071 / 3240) : ℚ) := by
  decide +kernel

theorem ordinary055_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((23 / 60) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 216) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary055_verified hl hr p).trans (by norm_num)

def ordinary056 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [1, 5, 7, 8, 9, 9], .window [2, 4, 7, 8, 9, 9], .window [3, 3, 8, 8, 8, 9], .window [3, 5, 6, 7, 9, 9], .window [3, 7, 7, 7, 7, 8], .window [5, 6, 6, 7, 7, 8], .upper]
  weights := ![(7 / 27), (10 / 27), (10 / 27), (3 / 5), (19 / 135), (4 / 135), (5 / 27), (32 / 135), (1 / 45), (34 / 135), (37 / 15)]
  low := (83 / 216)
  high := (101 / 261)

theorem ordinary056_verified : ordinary056.Verified ((3737 / 3915) : ℚ) := by
  decide +kernel

theorem ordinary056_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((83 / 216) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 261) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary056_verified hl hr p).trans (by norm_num)

def ordinary057 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [1, 2, 4], .window [0, 4, 7, 8, 9], .window [1, 3, 8, 8, 8], .window [1, 5, 5, 8, 9], .window [1, 5, 6, 7, 9], .window [2, 3, 6, 8, 9], .window [3, 3, 6, 7, 9], .window [4, 4, 5, 7, 8], .upper]
  weights := ![(55 / 196), (24 / 49), (69 / 196), (45 / 196), (23 / 196), (5 / 98), (39 / 196), (31 / 196), (71 / 196), (41 / 196), (120 / 49)]
  low := (101 / 261)
  high := (7 / 18)

theorem ordinary057_verified : ordinary057.Verified ((20 / 21) : ℚ) := by
  decide +kernel

theorem ordinary057_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((101 / 261) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((7 / 18) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary057_verified hl hr p).trans (by norm_num)

def ordinary058 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 7], .window [0, 1, 6], .window [0, 3, 4], .window [2, 2, 3], .window [1, 2, 7, 9, 9], .window [2, 4, 6, 8, 8], .window [3, 3, 7, 7, 8], .window [3, 5, 5, 6, 9], .window [4, 4, 5, 7, 8], .window [1, 8, 8, 8, 8, 8, 8], .upper]
  weights := ![(76 / 735), (439 / 735), (48 / 245), (212 / 735), (50 / 147), (61 / 735), (24 / 245), (47 / 147), (53 / 147), (46 / 735), (120 / 49)]
  low := (7 / 18)
  high := (535 / 1368)

theorem ordinary058_verified : ordinary058.Verified ((2675 / 2793) : ℚ) := by
  decide +kernel

theorem ordinary058_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((7 / 18) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((535 / 1368) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary058_verified hl hr p).trans (by norm_num)

def ordinary059 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 7], .window [0, 1, 6], .window [0, 3, 4], .window [2, 2, 3], .window [1, 2, 7, 9, 9], .window [2, 4, 6, 8, 8], .window [3, 3, 7, 7, 8], .window [3, 5, 5, 6, 9], .window [4, 4, 5, 7, 8], .window [1, 8, 8, 8, 8, 8, 8], .upper]
  weights := ![(76 / 735), (439 / 735), (48 / 245), (212 / 735), (50 / 147), (61 / 735), (24 / 245), (47 / 147), (53 / 147), (46 / 735), (120 / 49)]
  low := (535 / 1368)
  high := (46 / 117)

theorem ordinary059_verified : ordinary059.Verified ((1840 / 1911) : ℚ) := by
  decide +kernel

theorem ordinary059_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((535 / 1368) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary059_verified hl hr p).trans (by norm_num)

def ordinary060 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [0, 3, 4], .window [1, 2, 4], .window [1, 3, 3], .window [0, 7, 7, 7, 8, 9], .window [1, 6, 6, 8, 8, 9], .window [3, 3, 6, 8, 9, 9], .window [3, 5, 5, 7, 9, 9], .window [3, 6, 7, 7, 7, 8], .upper]
  weights := ![(1 / 20), (9 / 20), (9 / 20), (11 / 20), (1 / 36), (1 / 20), (67 / 180), (1 / 72), (11 / 40), (23 / 120), (175 / 72)]
  low := (46 / 117)
  high := (32 / 81)

theorem ordinary060_verified : ordinary060.Verified ((700 / 729) : ℚ) := by
  decide +kernel

theorem ordinary060_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((46 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((32 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary060_verified hl hr p).trans (by norm_num)

def ordinary061 : OrdinaryCertificate 10 10 where
  rows := ![.window [0, 0, 8, 9], .window [0, 5, 5, 7], .window [0, 5, 6, 6], .window [1, 1, 7, 8], .window [1, 3, 4, 9], .window [2, 2, 6, 7], .window [2, 4, 4, 7], .window [3, 3, 3, 8], .window [5, 5, 5, 7, 8, 8], .upper]
  weights := ![(18 / 55), (3 / 55), (16 / 55), (9 / 55), (37 / 55), (23 / 55), (9 / 55), (6 / 55), (1 / 5), (12 / 5)]
  low := (32 / 81)
  high := (25 / 63)

theorem ordinary061_verified : ordinary061.Verified ((20 / 21) : ℚ) := by
  decide +kernel

theorem ordinary061_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((32 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary061_verified hl hr p).trans (by norm_num)

def ordinary062 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 8, 9], .window [0, 3, 7, 7], .window [1, 1, 6, 9], .window [1, 1, 7, 8], .window [1, 5, 5, 6], .window [2, 3, 6, 6], .window [2, 4, 4, 7], .window [2, 5, 5, 5], .window [3, 3, 3, 8], .window [3, 5, 5, 8, 9, 9, 9], .upper]
  weights := ![(293 / 657), (71 / 657), (94 / 657), (373 / 1314), (32 / 219), (467 / 1314), (1 / 2), (95 / 657), (175 / 1314), (10 / 73), (175 / 73)]
  low := (25 / 63)
  high := (143 / 360)

theorem ordinary062_verified : ordinary062.Verified ((5005 / 5256) : ℚ) := by
  decide +kernel

theorem ordinary062_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((25 / 63) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((143 / 360) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary062_verified hl hr p).trans (by norm_num)

def ordinary063 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 8, 9], .window [1, 1, 7, 8], .window [1, 3, 4, 9], .window [2, 3, 5, 7], .window [2, 3, 6, 6], .window [2, 4, 5, 6], .window [3, 4, 4, 6], .window [3, 5, 5, 8, 9, 9, 9], .window [4, 7, 7, 7, 7, 8, 8], .window [5, 6, 7, 7, 7, 7, 9], .upper]
  weights := ![(1 / 2), (331 / 876), (107 / 438), (317 / 876), (161 / 876), (199 / 438), (121 / 876), (21 / 292), (11 / 438), (35 / 876), (175 / 73)]
  low := (143 / 360)
  high := (101 / 252)

theorem ordinary063_verified : ordinary063.Verified ((2525 / 2628) : ℚ) := by
  decide +kernel

theorem ordinary063_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((143 / 360) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 252) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary063_verified hl hr p).trans (by norm_num)

def ordinary064 : OrdinaryCertificate 10 10 where
  rows := ![.window [1, 1, 5], .window [1, 3, 3], .window [0, 4, 4, 9], .window [2, 2, 6, 7], .window [2, 5, 5, 5], .window [0, 5, 6, 8, 8], .window [1, 2, 6, 9, 9], .window [1, 3, 7, 7, 9], .window [3, 6, 6, 6, 6], .upper]
  weights := ![(55 / 437), (151 / 437), (1 / 2), (170 / 437), (109 / 874), (1 / 2), (85 / 874), (267 / 874), (3 / 874), (55 / 23)]
  low := (101 / 252)
  high := (239 / 594)

theorem ordinary064_verified : ordinary064.Verified ((1195 / 1242) : ℚ) := by
  decide +kernel

theorem ordinary064_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((101 / 252) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 594) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary064_verified hl hr p).trans (by norm_num)

def ordinary065 : OrdinaryCertificate 10 10 where
  rows := ![.window [1, 1, 5], .window [1, 3, 3], .window [0, 4, 4, 9], .window [2, 2, 6, 7], .window [2, 5, 5, 5], .window [0, 5, 6, 8, 8], .window [1, 2, 6, 9, 9], .window [1, 3, 7, 7, 9], .window [3, 6, 6, 6, 6], .upper]
  weights := ![(55 / 437), (151 / 437), (1 / 2), (170 / 437), (109 / 874), (1 / 2), (85 / 874), (267 / 874), (3 / 874), (55 / 23)]
  low := (239 / 594)
  high := (29 / 72)

theorem ordinary065_verified : ordinary065.Verified ((1595 / 1656) : ℚ) := by
  decide +kernel

theorem ordinary065_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((239 / 594) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary065_verified hl hr p).trans (by norm_num)

def ordinary066 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 1, 7, 9], .window [0, 3, 6, 8], .window [1, 2, 5, 9], .window [2, 3, 3, 9], .window [2, 4, 4, 7], .window [1, 5, 6, 7, 8], .window [2, 4, 6, 6, 9], .window [2, 5, 5, 7, 8], .window [4, 4, 5, 5, 9], .upper]
  weights := ![(1 / 69), (7 / 23), (47 / 69), (28 / 69), (11 / 69), (26 / 69), (19 / 69), (1 / 69), (1 / 23), (8 / 69), (55 / 23)]
  low := (29 / 72)
  high := (23 / 57)

theorem ordinary066_verified : ordinary066.Verified ((55 / 57) : ℚ) := by
  decide +kernel

theorem ordinary066_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((29 / 72) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 57) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary066_verified hl hr p).trans (by norm_num)

def ordinary067 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 1, 6], .window [0, 2, 5], .window [1, 3, 6, 7], .window [1, 4, 4, 8], .window [2, 4, 4, 7], .window [3, 4, 4, 6], .window [0, 4, 5, 9, 9], .window [3, 3, 3, 9, 9], .window [2, 4, 5, 8, 9, 9], .window [2, 4, 7, 8, 8, 8], .upper]
  weights := ![(21 / 115), (129 / 230), (171 / 230), (17 / 230), (1 / 115), (17 / 230), (59 / 230), (7 / 115), (21 / 115), (57 / 230), (55 / 23)]
  low := (23 / 57)
  high := (175 / 432)

theorem ordinary067_verified : ordinary067.Verified ((9625 / 9936) : ℚ) := by
  decide +kernel

theorem ordinary067_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((23 / 57) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 432) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary067_verified hl hr p).trans (by norm_num)

def ordinary068 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 7], .window [0, 1, 6], .window [1, 3, 3], .window [0, 2, 6, 9], .window [2, 4, 4, 7], .window [2, 5, 5, 5], .window [1, 6, 6, 7, 7], .window [2, 2, 6, 8, 9], .window [4, 4, 7, 8, 8, 8, 8], .window [5, 5, 5, 5, 9, 9, 9], .upper]
  weights := ![(81 / 322), (121 / 322), (1 / 2), (39 / 322), (101 / 322), (9 / 161), (20 / 161), (41 / 161), (30 / 161), (67 / 322), (55 / 23)]
  low := (175 / 432)
  high := (11 / 27)

theorem ordinary068_verified : ordinary068.Verified ((605 / 621) : ℚ) := by
  decide +kernel

theorem ordinary068_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((175 / 432) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((11 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary068_verified hl hr p).trans (by norm_num)

def ordinary069 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 2, 5], .window [1, 2, 4], .window [1, 3, 3], .window [0, 0, 8, 9], .window [1, 2, 7, 7], .window [1, 5, 5, 6], .window [3, 6, 6, 6, 6], .window [4, 4, 5, 7, 7], .window [2, 5, 5, 8, 9, 9, 9], .window [4, 4, 7, 8, 8, 8, 8], .endpointHigh 9 22]
  weights := ![(353 / 1040), (159 / 520), (803 / 2080), (687 / 2080), (457 / 2080), (23 / 260), (237 / 1040), (111 / 520), (281 / 2080), (139 / 1040), (55 / 208)]
  low := (11 / 27)
  high := (323 / 792)

theorem ordinary069_verified : ordinary069.Verified ((1825 / 1872) : ℚ) := by
  decide +kernel

theorem ordinary069_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((11 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 792) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary069_verified hl hr p).trans (by norm_num)

def ordinary070 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 7], .window [0, 1, 6], .window [1, 3, 3], .window [2, 2, 5, 8], .window [2, 4, 4, 7], .window [2, 5, 5, 5], .window [1, 6, 6, 7, 7], .window [2, 3, 6, 8, 8], .window [4, 4, 7, 8, 8, 8, 8], .endpointLow 9 22, .upper]
  weights := ![(1 / 4), (1 / 2), (3 / 8), (1 / 46), (35 / 92), (15 / 46), (1 / 8), (1 / 4), (11 / 92), 1, (31 / 23)]
  low := (323 / 792)
  high := (43 / 105)

theorem ordinary070_verified : ordinary070.Verified ((25933 / 26565) : ℚ) := by
  decide +kernel

theorem ordinary070_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((323 / 792) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 105) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary070_verified hl hr p).trans (by norm_num)

def ordinary071 : OrdinaryCertificate 11 10 where
  rows := ![.window [0, 0, 7], .window [0, 2, 5], .window [1, 2, 4], .window [1, 3, 3], .window [1, 2, 7, 7], .window [4, 4, 6, 6, 7], .window [5, 5, 5, 5, 7], .window [4, 4, 7, 8, 8, 8, 8], .window [6, 6, 6, 6, 7, 8, 8], .span 9, .endpointLow 9 22]
  weights := ![(1 / 4), (1 / 2), (39 / 92), (1 / 2), (7 / 92), (3 / 23), (1 / 8), (29 / 184), (17 / 92), (31 / 207), (176 / 207)]
  low := (43 / 105)
  high := (37 / 90)

theorem ordinary071_verified : ordinary071.Verified ((1819 / 1863) : ℚ) := by
  decide +kernel

theorem ordinary071_upper {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((43 / 105) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 90) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary071_verified hl hr p).trans (by norm_num)

def ordinaryLayer10Grid : OrdinaryGrid 27 10 where
  boundary := ![(37 / 99), (175 / 468), (46 / 123), (101 / 270), (64 / 171), (3 / 8), (461 / 1224), (17 / 45), (175 / 459), (313 / 819), (23 / 60), (83 / 216), (101 / 261), (7 / 18), (535 / 1368), (46 / 117), (32 / 81), (25 / 63), (143 / 360), (101 / 252), (239 / 594), (29 / 72), (23 / 57), (175 / 432), (11 / 27), (323 / 792), (43 / 105), (37 / 90)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary045_upper hl hr p
    · exact ordinary046_upper hl hr p
    · exact ordinary047_upper hl hr p
    · exact ordinary048_upper hl hr p
    · exact ordinary049_upper hl hr p
    · exact ordinary050_upper hl hr p
    · exact ordinary051_upper hl hr p
    · exact ordinary052_upper hl hr p
    · exact ordinary053_upper hl hr p
    · exact ordinary054_upper hl hr p
    · exact ordinary055_upper hl hr p
    · exact ordinary056_upper hl hr p
    · exact ordinary057_upper hl hr p
    · exact ordinary058_upper hl hr p
    · exact ordinary059_upper hl hr p
    · exact ordinary060_upper hl hr p
    · exact ordinary061_upper hl hr p
    · exact ordinary062_upper hl hr p
    · exact ordinary063_upper hl hr p
    · exact ordinary064_upper hl hr p
    · exact ordinary065_upper hl hr p
    · exact ordinary066_upper hl hr p
    · exact ordinary067_upper hl hr p
    · exact ordinary068_upper hl hr p
    · exact ordinary069_upper hl hr p
    · exact ordinary070_upper hl hr p
    · exact ordinary071_upper hl hr p


theorem ordinaryLayer10_bound {β : ℝ} {x : Fin 10 → ℝ}
    (hl : (((37 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 90) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer10Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
