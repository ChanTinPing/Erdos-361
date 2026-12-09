import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary072 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 6, 6, 8], .window [2, 3, 5, 10], .window [2, 4, 6, 8], .window [3, 4, 4, 9], .window [5, 5, 5, 5], .window [1, 3, 8, 10, 10], .window [1, 3, 9, 9, 10], .window [2, 6, 7, 7, 10], .window [4, 5, 7, 9, 9, 10], .window [8, 8, 8, 8, 8, 8, 8], .upper]
  weights := ![(17 / 23), (6 / 23), (12 / 23), (29 / 69), (5 / 23), (1 / 12), (1 / 69), (17 / 69), (4 / 69), (10 / 69), (1 / 23), (11 / 4)]
  low := (37 / 108)
  high := (239 / 693)

theorem ordinary072_verified : ordinary072.Verified ((239 / 252) : ℚ) := by
  decide +kernel

theorem ordinary072_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((37 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 693) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary072_verified hl hr p).trans (by norm_num)

def ordinary073 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 6, 6, 8], .window [2, 3, 5, 10], .window [2, 4, 6, 8], .window [3, 4, 4, 9], .window [5, 5, 5, 5], .window [1, 3, 8, 10, 10], .window [1, 3, 9, 9, 10], .window [2, 6, 7, 7, 10], .window [4, 5, 7, 9, 9, 10], .window [8, 8, 8, 8, 8, 8, 8], .upper]
  weights := ![(17 / 23), (6 / 23), (12 / 23), (29 / 69), (5 / 23), (1 / 12), (1 / 69), (17 / 69), (4 / 69), (10 / 69), (1 / 23), (11 / 4)]
  low := (239 / 693)
  high := (25 / 72)

theorem ordinary073_verified : ordinary073.Verified ((275 / 288) : ℚ) := by
  decide +kernel

theorem ordinary073_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((239 / 693) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary073_verified hl hr p).trans (by norm_num)

def ordinary074 : OrdinaryCertificate 11 11 where
  rows := ![.window [0, 1, 7], .window [0, 3, 5], .window [0, 4, 4], .window [1, 2, 5], .window [1, 3, 4], .window [2, 2, 4], .window [5, 6, 8, 8, 9, 9, 10], .window [6, 6, 7, 7, 9, 10, 10], .window [6, 6, 7, 8, 8, 10, 10], .window [7, 7, 7, 8, 8, 9, 9], .upper]
  weights := ![(95 / 218), (115 / 218), (4 / 109), (10 / 109), (103 / 218), (99 / 218), (83 / 218), (45 / 218), (45 / 436), (7 / 436), (297 / 109)]
  low := (25 / 72)
  high := (535 / 1539)

theorem ordinary074_verified : ordinary074.Verified ((5885 / 6213) : ℚ) := by
  decide +kernel

theorem ordinary074_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((25 / 72) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((535 / 1539) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary074_verified hl hr p).trans (by norm_num)

def ordinary075 : OrdinaryCertificate 11 11 where
  rows := ![.window [0, 1, 7], .window [0, 3, 5], .window [0, 4, 4], .window [1, 2, 5], .window [1, 3, 4], .window [2, 2, 4], .window [5, 6, 8, 8, 9, 9, 10], .window [6, 6, 7, 7, 9, 10, 10], .window [6, 6, 7, 8, 8, 10, 10], .window [7, 7, 7, 8, 8, 9, 9], .upper]
  weights := ![(95 / 218), (115 / 218), (4 / 109), (10 / 109), (103 / 218), (99 / 218), (83 / 218), (45 / 218), (45 / 436), (7 / 436), (297 / 109)]
  low := (535 / 1539)
  high := (23 / 66)

theorem ordinary075_verified : ordinary075.Verified ((207 / 218) : ℚ) := by
  decide +kernel

theorem ordinary075_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((535 / 1539) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 66) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary075_verified hl hr p).trans (by norm_num)

def ordinary076 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [0, 3, 5], .window [1, 2, 5], .window [1, 3, 4], .window [2, 3, 3], .window [3, 5, 8, 8, 9, 10], .window [4, 4, 7, 8, 10, 10], .window [4, 4, 7, 9, 9, 10], .window [4, 6, 6, 7, 10, 10], .window [5, 6, 7, 7, 9, 9], .upper]
  weights := ![(38 / 135), (52 / 81), (31 / 405), (14 / 45), (11 / 27), (19 / 405), (19 / 45), (7 / 45), (8 / 81), (34 / 405), (77 / 405), (220 / 81)]
  low := (23 / 66)
  high := (101 / 288)

theorem ordinary076_verified : ordinary076.Verified ((5555 / 5832) : ℚ) := by
  decide +kernel

theorem ordinary076_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((23 / 66) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 288) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary076_verified hl hr p).trans (by norm_num)

def ordinary077 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [1, 3, 4], .window [2, 2, 4], .window [1, 2, 9, 9, 10], .window [1, 5, 7, 8, 10], .window [1, 6, 7, 8, 9], .window [2, 4, 7, 8, 10], .window [3, 4, 5, 9, 10], .window [3, 5, 7, 8, 8], .window [4, 4, 4, 9, 10], .upper]
  weights := ![(12 / 53), (41 / 53), (12 / 53), (1 / 53), (5 / 53), (12 / 53), (12 / 53), (5 / 53), (29 / 53), (12 / 53), (2 / 53), (143 / 53)]
  low := (101 / 288)
  high := (143 / 405)

theorem ordinary077_verified : ordinary077.Verified ((20449 / 21465) : ℚ) := by
  decide +kernel

theorem ordinary077_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((101 / 288) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((143 / 405) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary077_verified hl hr p).trans (by norm_num)

def ordinary078 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [1, 3, 4], .window [2, 2, 4], .window [1, 2, 9, 9, 10], .window [1, 5, 7, 8, 10], .window [1, 6, 7, 8, 9], .window [2, 4, 7, 8, 10], .window [3, 4, 5, 9, 10], .window [3, 5, 7, 8, 8], .window [4, 4, 4, 9, 10], .upper]
  weights := ![(12 / 53), (41 / 53), (12 / 53), (1 / 53), (5 / 53), (12 / 53), (12 / 53), (5 / 53), (29 / 53), (12 / 53), (2 / 53), (143 / 53)]
  low := (143 / 405)
  high := (35 / 99)

theorem ordinary078_verified : ordinary078.Verified ((455 / 477) : ℚ) := by
  decide +kernel

theorem ordinary078_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((143 / 405) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary078_verified hl hr p).trans (by norm_num)

def ordinary079 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 3, 5], .window [1, 2, 5], .window [0, 2, 9, 10, 10], .window [0, 6, 6, 9, 10], .window [0, 6, 8, 8, 9], .window [2, 3, 6, 10, 10], .window [3, 3, 7, 9, 9], .window [3, 4, 6, 8, 10], .window [4, 4, 7, 7, 9], .window [5, 5, 6, 6, 9], .upper]
  weights := ![(15 / 53), (13 / 53), (38 / 53), (6 / 53), (8 / 159), (49 / 159), (9 / 53), (16 / 159), (61 / 159), (49 / 159), (1 / 53), (143 / 53)]
  low := (35 / 99)
  high := (16 / 45)

theorem ordinary079_verified : ordinary079.Verified ((2288 / 2385) : ℚ) := by
  decide +kernel

theorem ordinary079_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((35 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((16 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary079_verified hl hr p).trans (by norm_num)

def ordinary080 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 8, 10], .window [0, 3, 6, 10], .window [0, 3, 7, 9], .window [0, 5, 6, 8], .window [1, 5, 6, 7], .window [2, 2, 7, 8], .window [2, 3, 5, 9], .window [2, 4, 4, 9], .window [3, 3, 5, 8], .window [3, 6, 8, 8, 9, 10, 10], .window [5, 5, 7, 7, 10, 10, 10], .upper]
  weights := ![(293 / 664), (87 / 332), (145 / 664), (13 / 166), (371 / 664), (53 / 332), (15 / 83), (1 / 2), (79 / 664), (67 / 664), (21 / 664), (220 / 83)]
  low := (16 / 45)
  high := (46 / 129)

theorem ordinary080_verified : ordinary080.Verified ((10120 / 10707) : ℚ) := by
  decide +kernel

theorem ordinary080_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((16 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 129) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary080_verified hl hr p).trans (by norm_num)

def ordinary081 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 2, 7, 10], .window [0, 3, 8, 8], .window [0, 4, 6, 9], .window [0, 6, 6, 7], .window [1, 2, 6, 10], .window [1, 2, 7, 9], .window [1, 4, 4, 10], .window [1, 5, 5, 8], .window [3, 3, 4, 9], .window [3, 3, 5, 8], .window [2, 5, 8, 9, 9, 9], .upper]
  weights := ![(23 / 54), (1 / 9), (5 / 54), (10 / 27), (1 / 6), (11 / 54), (11 / 27), (2 / 9), (5 / 54), (19 / 54), (11 / 54), (143 / 54)]
  low := (46 / 129)
  high := (29 / 81)

theorem ordinary081_verified : ordinary081.Verified ((4147 / 4374) : ℚ) := by
  decide +kernel

theorem ordinary081_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((46 / 129) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary081_verified hl hr p).trans (by norm_num)

def ordinary082 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 2, 7, 10], .window [0, 3, 8, 8], .window [0, 4, 6, 9], .window [0, 6, 6, 7], .window [1, 2, 6, 10], .window [1, 2, 7, 9], .window [1, 4, 4, 10], .window [1, 5, 5, 8], .window [3, 3, 4, 9], .window [3, 3, 5, 8], .window [2, 5, 8, 9, 9, 9], .upper]
  weights := ![(23 / 54), (1 / 9), (5 / 54), (10 / 27), (1 / 6), (11 / 54), (11 / 27), (2 / 9), (5 / 54), (19 / 54), (11 / 54), (143 / 54)]
  low := (29 / 81)
  high := (43 / 120)

theorem ordinary082_verified : ordinary082.Verified ((6149 / 6480) : ℚ) := by
  decide +kernel

theorem ordinary082_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((29 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 120) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary082_verified hl hr p).trans (by norm_num)

def ordinary083 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 2, 7, 10], .window [0, 3, 8, 8], .window [0, 4, 6, 9], .window [0, 6, 6, 7], .window [1, 2, 6, 10], .window [1, 2, 7, 9], .window [1, 4, 4, 10], .window [1, 5, 5, 8], .window [3, 3, 4, 9], .window [3, 3, 5, 8], .window [2, 5, 8, 9, 9, 9], .upper]
  weights := ![(23 / 54), (1 / 9), (5 / 54), (10 / 27), (1 / 6), (11 / 54), (11 / 27), (2 / 9), (5 / 54), (19 / 54), (11 / 54), (143 / 54)]
  low := (43 / 120)
  high := (175 / 486)

theorem ordinary083_verified : ordinary083.Verified ((25025 / 26244) : ℚ) := by
  decide +kernel

theorem ordinary083_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((43 / 120) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 486) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary083_verified hl hr p).trans (by norm_num)

def ordinary084 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 8, 10], .window [0, 2, 7, 10], .window [0, 5, 6, 8], .window [1, 3, 5, 10], .window [1, 3, 6, 9], .window [1, 5, 5, 8], .window [2, 4, 4, 9], .window [2, 4, 6, 7], .window [3, 3, 5, 8], .window [2, 6, 8, 8, 9, 10, 10], .window [7, 7, 7, 7, 7, 8, 10], .upper]
  weights := ![(13 / 79), (34 / 79), (32 / 79), (18 / 79), (39 / 79), (9 / 79), (37 / 79), (5 / 79), (11 / 79), (3 / 79), (8 / 79), (209 / 79)]
  low := (175 / 486)
  high := (13 / 36)

theorem ordinary084_verified : ordinary084.Verified ((2717 / 2844) : ℚ) := by
  decide +kernel

theorem ordinary084_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((175 / 486) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((13 / 36) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary084_verified hl hr p).trans (by norm_num)

def ordinary085 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 0, 9, 10], .window [0, 4, 7, 8], .window [0, 5, 6, 8], .window [1, 2, 8, 8], .window [1, 5, 5, 8], .window [1, 5, 6, 7], .window [2, 2, 6, 9], .window [2, 4, 4, 9], .window [3, 3, 3, 10], .window [1, 2, 10, 10, 10, 10, 10], .window [2, 8, 8, 8, 8, 9, 10], .upper]
  weights := ![(163 / 474), (1 / 4), (59 / 948), (209 / 1896), (89 / 948), (3 / 4), (89 / 474), (3 / 8), (1 / 3), (29 / 632), (59 / 632), (209 / 79)]
  low := (13 / 36)
  high := (101 / 279)

theorem ordinary085_verified : ordinary085.Verified ((21109 / 22041) : ℚ) := by
  decide +kernel

theorem ordinary085_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((13 / 36) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 279) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary085_verified hl hr p).trans (by norm_num)

def ordinary086 : OrdinaryCertificate 12 11 where
  rows := ![.window [1, 1, 6], .window [2, 3, 3], .window [0, 5, 5, 9], .window [2, 4, 6, 7], .window [0, 0, 10, 10, 10], .window [0, 6, 8, 8, 8], .window [1, 5, 8, 8, 8], .window [2, 4, 6, 9, 9], .window [2, 4, 7, 8, 9], .window [3, 5, 7, 7, 8], .window [4, 4, 4, 9, 9], .upper]
  weights := ![(379 / 900), (109 / 300), (64 / 225), (26 / 75), (1 / 3), (11 / 225), (71 / 450), (11 / 60), (8 / 75), (41 / 150), (109 / 900), (66 / 25)]
  low := (101 / 279)
  high := (323 / 891)

theorem ordinary086_verified : ordinary086.Verified ((646 / 675) : ℚ) := by
  decide +kernel

theorem ordinary086_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((101 / 279) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 891) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary086_verified hl hr p).trans (by norm_num)

def ordinary087 : OrdinaryCertificate 12 11 where
  rows := ![.window [1, 1, 6], .window [1, 3, 4], .window [2, 3, 3], .window [0, 0, 9, 10], .window [3, 4, 6, 6], .window [4, 5, 5, 5], .window [0, 0, 10, 10, 10], .window [0, 5, 8, 8, 9], .window [1, 3, 7, 9, 10], .window [2, 2, 8, 9, 9], .window [2, 7, 7, 7, 7], .upper]
  weights := ![(617 / 2175), (916 / 2175), (91 / 870), (1 / 435), (779 / 2175), (32 / 145), (143 / 435), (49 / 145), (1 / 87), (47 / 145), (43 / 174), (66 / 25)]
  low := (323 / 891)
  high := (23 / 63)

theorem ordinary087_verified : ordinary087.Verified ((506 / 525) : ℚ) := by
  decide +kernel

theorem ordinary087_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((323 / 891) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary087_verified hl hr p).trans (by norm_num)

def ordinary088 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 2, 6], .window [1, 1, 6], .window [0, 0, 9, 10], .window [0, 3, 6, 10], .window [2, 2, 5, 10], .window [2, 4, 4, 9], .window [2, 7, 7, 7, 7], .window [3, 3, 8, 8, 8], .window [4, 5, 5, 7, 9], .window [2, 4, 5, 10, 10, 10], .window [2, 5, 5, 9, 10, 10], .upper]
  weights := ![(1 / 6), (1 / 2), (1 / 4), (1 / 3), (31 / 300), (383 / 1200), (101 / 600), (1 / 3), (49 / 150), (7 / 200), (5 / 48), (66 / 25)]
  low := (23 / 63)
  high := (683 / 1863)

theorem ordinary088_verified : ordinary088.Verified ((15026 / 15525) : ℚ) := by
  decide +kernel

theorem ordinary088_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((23 / 63) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((683 / 1863) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary088_verified hl hr p).trans (by norm_num)

def ordinary089 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 1, 7], .window [0, 2, 6], .window [0, 5, 5, 9], .window [1, 2, 7, 9], .window [1, 3, 7, 8], .window [1, 4, 4, 10], .window [2, 3, 8, 8, 9], .window [2, 5, 7, 7, 9], .window [5, 5, 6, 6, 8], .window [0, 6, 8, 9, 9, 9], .window [3, 4, 5, 9, 10, 10], .upper]
  weights := ![(3 / 25), (17 / 25), (19 / 150), (1 / 60), (53 / 100), (1 / 3), (41 / 300), (1 / 6), (37 / 300), (11 / 150), (1 / 3), (66 / 25)]
  low := (683 / 1863)
  high := (175 / 477)

theorem ordinary089_verified : ordinary089.Verified ((154 / 159) : ℚ) := by
  decide +kernel

theorem ordinary089_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((683 / 1863) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 477) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary089_verified hl hr p).trans (by norm_num)

def ordinary090 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 2, 6], .window [0, 4, 5, 10], .window [1, 5, 6, 7], .window [2, 3, 4, 10], .window [3, 3, 3, 10], .window [3, 3, 5, 8], .window [1, 3, 8, 8, 10], .window [1, 4, 7, 9, 9], .window [1, 5, 7, 7, 10], .window [2, 5, 6, 9, 9, 10], .window [5, 5, 7, 8, 8, 8], .upper]
  weights := ![(43 / 60), (17 / 60), (1 / 4), (1 / 4), (3 / 20), (11 / 300), (17 / 75), (7 / 15), (17 / 300), (1 / 30), (17 / 100), (66 / 25)]
  low := (175 / 477)
  high := (53 / 144)

theorem ordinary090_verified : ordinary090.Verified ((583 / 600) : ℚ) := by
  decide +kernel

theorem ordinary090_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((175 / 477) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 144) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary090_verified hl hr p).trans (by norm_num)

def ordinary091 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 0, 8], .window [2, 3, 3], .window [1, 2, 6, 10], .window [1, 2, 7, 9], .window [1, 5, 6, 7], .window [2, 5, 5, 7], .window [4, 4, 5, 6], .window [0, 0, 10, 10, 10], .window [1, 6, 7, 9, 9, 9], .window [1, 8, 8, 8, 8, 8], .window [6, 7, 7, 7, 7, 7], .upper]
  weights := ![(7 / 40), (1 / 2), (1 / 40), (139 / 400), (49 / 200), (51 / 400), (1 / 2), (13 / 40), (87 / 400), (33 / 200), (1 / 80), (66 / 25)]
  low := (53 / 144)
  high := (10 / 27)

theorem ordinary091_verified : ordinary091.Verified ((44 / 45) : ℚ) := by
  decide +kernel

theorem ordinary091_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((53 / 144) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((10 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary091_verified hl hr p).trans (by norm_num)

def ordinary092 : OrdinaryCertificate 12 11 where
  rows := ![.window [0, 4, 4], .window [1, 1, 6], .window [2, 2, 4], .window [2, 3, 3], .window [0, 0, 9, 10], .window [0, 6, 6, 7], .window [1, 7, 7, 7, 8], .window [5, 5, 5, 7, 8], .window [2, 7, 8, 8, 8, 8], .window [3, 4, 4, 10, 10, 10], .window [1, 6, 9, 9, 9, 9, 9], .endpointHigh 10 25]
  weights := ![(16355 / 70029), (26518 / 70029), (15265 / 70029), (29501 / 70029), (6178 / 23343), (16606 / 70029), (6694 / 70029), (1 / 3), (9998 / 70029), (11027 / 70029), (3433 / 23343), (66 / 251)]
  low := (10 / 27)
  high := (37 / 99)

theorem ordinary092_verified : ordinary092.Verified ((18502 / 18825) : ℚ) := by
  decide +kernel

theorem ordinary092_upper {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((10 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary092_verified hl hr p).trans (by norm_num)

def ordinaryLayer11Grid : OrdinaryGrid 21 11 where
  boundary := ![(37 / 108), (239 / 693), (25 / 72), (535 / 1539), (23 / 66), (101 / 288), (143 / 405), (35 / 99), (16 / 45), (46 / 129), (29 / 81), (43 / 120), (175 / 486), (13 / 36), (101 / 279), (323 / 891), (23 / 63), (683 / 1863), (175 / 477), (53 / 144), (10 / 27), (37 / 99)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary072_upper hl hr p
    · exact ordinary073_upper hl hr p
    · exact ordinary074_upper hl hr p
    · exact ordinary075_upper hl hr p
    · exact ordinary076_upper hl hr p
    · exact ordinary077_upper hl hr p
    · exact ordinary078_upper hl hr p
    · exact ordinary079_upper hl hr p
    · exact ordinary080_upper hl hr p
    · exact ordinary081_upper hl hr p
    · exact ordinary082_upper hl hr p
    · exact ordinary083_upper hl hr p
    · exact ordinary084_upper hl hr p
    · exact ordinary085_upper hl hr p
    · exact ordinary086_upper hl hr p
    · exact ordinary087_upper hl hr p
    · exact ordinary088_upper hl hr p
    · exact ordinary089_upper hl hr p
    · exact ordinary090_upper hl hr p
    · exact ordinary091_upper hl hr p
    · exact ordinary092_upper hl hr p


theorem ordinaryLayer11_bound {β : ℝ} {x : Fin 11 → ℝ}
    (hl : (((37 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer11Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
