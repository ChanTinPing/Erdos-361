import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary121 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 2, 8], .window [0, 4, 6], .window [1, 3, 6], .window [2, 4, 4], .window [0, 5, 9, 10], .window [1, 7, 7, 9], .window [4, 5, 7, 8], .window [1, 2, 11, 12, 12], .window [1, 4, 9, 12, 12], .window [2, 5, 9, 11, 11], .window [3, 6, 9, 10, 10], .window [3, 7, 10, 11, 11, 12, 12], .upper]
  weights := ![(1 / 2), (1 / 5), (11 / 20), (1 / 10), (3 / 10), (3 / 20), (1 / 2), (1 / 5), (1 / 10), (1 / 5), (1 / 4), (1 / 5), (13 / 4)]
  low := (37 / 126)
  high := (53 / 180)

theorem ordinary121_verified : ordinary121.Verified ((689 / 720) : ℚ) := by
  decide +kernel

theorem ordinary121_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((37 / 126) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 180) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary121_verified hl hr p).trans (by norm_num)

def ordinary122 : OrdinaryCertificate 13 13 where
  rows := ![.window [1, 3, 6], .window [2, 4, 4], .window [0, 1, 11, 12], .window [0, 7, 8, 9], .window [1, 4, 8, 11], .window [1, 7, 7, 9], .window [2, 5, 6, 11], .window [2, 5, 7, 10], .window [3, 4, 5, 12], .window [6, 6, 6, 6], .window [2, 8, 8, 9, 11], .window [3, 6, 9, 10, 10], .upper]
  weights := ![(5 / 18), (2 / 9), (5 / 9), (4 / 9), (1 / 9), (1 / 18), (1 / 9), (4 / 9), (4 / 9), (1 / 12), (2 / 9), (5 / 18), (13 / 4)]
  low := (53 / 180)
  high := (175 / 594)

theorem ordinary122_verified : ordinary122.Verified ((2275 / 2376) : ℚ) := by
  decide +kernel

theorem ordinary122_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((53 / 180) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 594) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary122_verified hl hr p).trans (by norm_num)

def ordinary123 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 1, 9], .window [0, 3, 7], .window [0, 4, 6], .window [1, 2, 7], .window [1, 3, 6], .window [1, 4, 5], .window [2, 3, 5], .window [3, 3, 4], .window [3, 7, 10, 10, 11, 12, 12], .window [5, 8, 8, 10, 11, 11, 12], .window [5, 9, 9, 9, 10, 11, 12], .window [8, 8, 9, 9, 9, 10, 12], .upper]
  weights := ![(1 / 100), (93 / 500), (201 / 250), (323 / 500), (49 / 250), (37 / 250), (177 / 500), (6 / 125), (21 / 125), (167 / 500), (41 / 250), (83 / 500), (403 / 125)]
  low := (175 / 594)
  high := (23 / 78)

theorem ordinary123_verified : ordinary123.Verified ((713 / 750) : ℚ) := by
  decide +kernel

theorem ordinary123_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((175 / 594) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 78) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary123_verified hl hr p).trans (by norm_num)

def ordinary124 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 9], .window [0, 4, 6], .window [1, 2, 7], .window [1, 4, 5], .window [2, 3, 5], .window [1, 8, 8, 10, 12, 12], .window [2, 7, 10, 10, 11, 11], .window [3, 7, 7, 11, 11, 12], .window [4, 4, 9, 11, 11, 12], .window [6, 6, 7, 9, 11, 12], .window [6, 6, 9, 10, 10, 10], .window [6, 7, 8, 8, 11, 11], .window [7, 7, 9, 9, 9, 10], .upper]
  weights := ![(397 / 1116), (719 / 1116), (3 / 31), (23 / 124), (101 / 124), (101 / 279), (11 / 124), (23 / 124), (95 / 1116), (1 / 186), (77 / 744), (77 / 558), (335 / 2232), (299 / 93)]
  low := (23 / 78)
  high := (101 / 342)

theorem ordinary124_verified : ordinary124.Verified ((30199 / 31806) : ℚ) := by
  decide +kernel

theorem ordinary124_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((23 / 78) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 342) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary124_verified hl hr p).trans (by norm_num)

def ordinary125 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 3, 7], .window [0, 4, 6], .window [1, 2, 7], .window [2, 3, 5], .window [0, 9, 9, 9, 10], .window [1, 4, 8, 12, 12], .window [1, 4, 10, 11, 11], .window [2, 3, 10, 10, 12], .window [2, 5, 7, 11, 12], .window [3, 6, 8, 9, 11], .window [4, 4, 9, 10, 10], .window [5, 5, 8, 8, 11], .window [5, 6, 6, 8, 12], .upper]
  weights := ![(966 / 2257), (706 / 2257), (1060 / 2257), (635 / 2257), (585 / 2257), (541 / 2257), (656 / 2257), (331 / 2257), (231 / 2257), (325 / 2257), (177 / 2257), (389 / 2257), (613 / 2257), (195 / 61)]
  low := (101 / 342)
  high := (8 / 27)

theorem ordinary125_verified : ordinary125.Verified ((520 / 549) : ℚ) := by
  decide +kernel

theorem ordinary125_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((101 / 342) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((8 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary125_verified hl hr p).trans (by norm_num)

def ordinary126 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 10, 12], .window [0, 4, 7, 12], .window [0, 4, 9, 10], .window [0, 6, 6, 11], .window [1, 2, 9, 11], .window [1, 3, 8, 11], .window [1, 5, 7, 10], .window [2, 3, 7, 11], .window [2, 4, 6, 11], .window [2, 5, 8, 8], .window [2, 6, 6, 9], .window [3, 5, 5, 10], .window [3, 6, 7, 9, 12], .upper]
  weights := ![(1 / 4), (47 / 132), (7 / 22), (5 / 66), (59 / 264), (43 / 132), (53 / 264), (13 / 264), (43 / 132), (89 / 264), (17 / 264), (61 / 264), (13 / 33), (104 / 33)]
  low := (8 / 27)
  high := (323 / 1089)

theorem ordinary126_verified : ordinary126.Verified ((33592 / 35937) : ℚ) := by
  decide +kernel

theorem ordinary126_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((8 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 1089) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary126_verified hl hr p).trans (by norm_num)

def ordinary127 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 10, 12], .window [0, 4, 7, 12], .window [0, 4, 9, 10], .window [0, 6, 6, 11], .window [1, 2, 9, 11], .window [1, 3, 8, 11], .window [1, 5, 7, 10], .window [2, 3, 7, 11], .window [2, 4, 6, 11], .window [2, 5, 8, 8], .window [2, 6, 6, 9], .window [3, 5, 5, 10], .window [3, 6, 7, 9, 12], .upper]
  weights := ![(1 / 4), (47 / 132), (7 / 22), (5 / 66), (59 / 264), (43 / 132), (53 / 264), (13 / 264), (43 / 132), (89 / 264), (17 / 264), (61 / 264), (13 / 33), (104 / 33)]
  low := (323 / 1089)
  high := (313 / 1053)

theorem ordinary127_verified : ordinary127.Verified ((2504 / 2673) : ℚ) := by
  decide +kernel

theorem ordinary127_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((323 / 1089) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 1053) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary127_verified hl hr p).trans (by norm_num)

def ordinary128 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 10, 12], .window [0, 4, 7, 12], .window [0, 4, 9, 10], .window [0, 6, 6, 11], .window [1, 2, 9, 11], .window [1, 3, 8, 11], .window [1, 5, 7, 10], .window [2, 3, 7, 11], .window [2, 4, 6, 11], .window [2, 5, 8, 8], .window [2, 6, 6, 9], .window [3, 5, 5, 10], .window [3, 6, 7, 9, 12], .upper]
  weights := ![(1 / 4), (47 / 132), (7 / 22), (5 / 66), (59 / 264), (43 / 132), (53 / 264), (13 / 264), (43 / 132), (89 / 264), (17 / 264), (61 / 264), (13 / 33), (104 / 33)]
  low := (313 / 1053)
  high := (35 / 117)

theorem ordinary128_verified : ordinary128.Verified ((280 / 297) : ℚ) := by
  decide +kernel

theorem ordinary128_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((313 / 1053) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary128_verified hl hr p).trans (by norm_num)

def ordinary129 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 10, 12], .window [0, 4, 8, 11], .window [0, 6, 7, 10], .window [1, 5, 7, 10], .window [1, 5, 8, 9], .window [2, 2, 7, 12], .window [2, 3, 7, 11], .window [2, 3, 8, 10], .window [2, 5, 5, 11], .window [3, 3, 5, 12], .window [3, 6, 6, 8], .window [4, 4, 6, 9], .window [2, 7, 9, 11, 11, 12, 12], .upper]
  weights := ![(9 / 20), (43 / 190), (123 / 380), (7 / 95), (181 / 380), (2 / 19), (137 / 380), (29 / 190), (53 / 380), (13 / 76), (11 / 76), (147 / 380), (13 / 95), (299 / 95)]
  low := (35 / 117)
  high := (683 / 2277)

theorem ordinary129_verified : ordinary129.Verified ((8879 / 9405) : ℚ) := by
  decide +kernel

theorem ordinary129_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((35 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((683 / 2277) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary129_verified hl hr p).trans (by norm_num)

def ordinary130 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 10, 12], .window [0, 4, 8, 11], .window [0, 6, 7, 10], .window [1, 5, 7, 10], .window [1, 5, 8, 9], .window [2, 2, 7, 12], .window [2, 3, 7, 11], .window [2, 3, 8, 10], .window [2, 5, 5, 11], .window [3, 3, 5, 12], .window [3, 6, 6, 8], .window [4, 4, 6, 9], .window [2, 7, 9, 11, 11, 12, 12], .upper]
  weights := ![(9 / 20), (43 / 190), (123 / 380), (7 / 95), (181 / 380), (2 / 19), (137 / 380), (29 / 190), (53 / 380), (13 / 76), (11 / 76), (147 / 380), (13 / 95), (299 / 95)]
  low := (683 / 2277)
  high := (3 / 10)

theorem ordinary130_verified : ordinary130.Verified ((897 / 950) : ℚ) := by
  decide +kernel

theorem ordinary130_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((683 / 2277) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((3 / 10) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary130_verified hl hr p).trans (by norm_num)

def ordinary131 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [1, 3, 5], .window [3, 3, 3], .window [4, 7, 9, 10, 10, 12, 12], .window [4, 7, 9, 10, 11, 11, 12], .window [6, 6, 8, 10, 11, 11, 12], .window [6, 7, 7, 10, 11, 11, 12], .window [6, 8, 8, 8, 10, 12, 12], .window [7, 8, 8, 9, 10, 10, 12], .window [8, 8, 9, 9, 9, 9, 12], .upper]
  weights := ![(15 / 43), (28 / 43), (28 / 43), (15 / 43), (28 / 129), (1 / 258), (89 / 258), (9 / 86), (13 / 258), (23 / 258), (26 / 129), (29 / 258), (403 / 129)]
  low := (3 / 10)
  high := (46 / 153)

theorem ordinary131_verified : ordinary131.Verified ((18538 / 19737) : ℚ) := by
  decide +kernel

theorem ordinary131_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((3 / 10) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 153) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary131_verified hl hr p).trans (by norm_num)

def ordinary132 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [0, 6, 9, 11, 12, 12], .window [1, 7, 8, 10, 12, 12], .window [1, 7, 8, 11, 11, 12], .window [1, 9, 9, 10, 10, 11], .window [4, 6, 7, 10, 11, 12], .window [5, 5, 8, 10, 11, 11], .window [5, 8, 8, 8, 9, 12], .window [7, 7, 8, 9, 9, 10], .upper]
  weights := ![(21 / 80), (97 / 160), (97 / 160), (21 / 160), (139 / 480), (21 / 160), (3 / 32), (1 / 10), (1 / 5), (21 / 80), (33 / 320), (3 / 16), (9 / 64), (299 / 96)]
  low := (46 / 153)
  high := (461 / 1530)

theorem ordinary132_verified : ordinary132.Verified ((137839 / 146880) : ℚ) := by
  decide +kernel

theorem ordinary132_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((46 / 153) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1530) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary132_verified hl hr p).trans (by norm_num)

def ordinary133 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [0, 6, 9, 11, 12, 12], .window [1, 7, 8, 10, 12, 12], .window [1, 7, 8, 11, 11, 12], .window [1, 9, 9, 10, 10, 11], .window [4, 6, 7, 10, 11, 12], .window [5, 5, 8, 10, 11, 11], .window [5, 8, 8, 8, 9, 12], .window [7, 7, 8, 9, 9, 10], .upper]
  weights := ![(21 / 80), (97 / 160), (97 / 160), (21 / 160), (139 / 480), (21 / 160), (3 / 32), (1 / 10), (1 / 5), (21 / 80), (33 / 320), (3 / 16), (9 / 64), (299 / 96)]
  low := (461 / 1530)
  high := (239 / 792)

theorem ordinary133_verified : ordinary133.Verified ((71461 / 76032) : ℚ) := by
  decide +kernel

theorem ordinary133_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((461 / 1530) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 792) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary133_verified hl hr p).trans (by norm_num)

def ordinary134 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [0, 6, 9, 11, 12, 12], .window [1, 7, 8, 10, 12, 12], .window [1, 7, 8, 11, 11, 12], .window [1, 9, 9, 10, 10, 11], .window [4, 6, 7, 10, 11, 12], .window [5, 5, 8, 10, 11, 11], .window [5, 8, 8, 8, 9, 12], .window [7, 7, 8, 9, 9, 10], .upper]
  weights := ![(21 / 80), (97 / 160), (97 / 160), (21 / 160), (139 / 480), (21 / 160), (3 / 32), (1 / 10), (1 / 5), (21 / 80), (33 / 320), (3 / 16), (9 / 64), (299 / 96)]
  low := (239 / 792)
  high := (10 / 33)

theorem ordinary134_verified : ordinary134.Verified ((1495 / 1584) : ℚ) := by
  decide +kernel

theorem ordinary134_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((239 / 792) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((10 / 33) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary134_verified hl hr p).trans (by norm_num)

def ordinary135 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [2, 3, 4], .window [3, 3, 3], .window [0, 6, 9, 11, 12, 12], .window [1, 7, 8, 10, 12, 12], .window [1, 7, 8, 11, 11, 12], .window [1, 9, 9, 10, 10, 11], .window [4, 6, 7, 10, 11, 12], .window [5, 5, 8, 10, 11, 11], .window [5, 8, 8, 8, 9, 12], .window [7, 7, 8, 9, 9, 10], .upper]
  weights := ![(21 / 80), (97 / 160), (97 / 160), (21 / 160), (139 / 480), (21 / 160), (3 / 32), (1 / 10), (1 / 5), (21 / 80), (33 / 320), (3 / 16), (9 / 64), (299 / 96)]
  low := (10 / 33)
  high := (101 / 333)

theorem ordinary135_verified : ordinary135.Verified ((30199 / 31968) : ℚ) := by
  decide +kernel

theorem ordinary135_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((10 / 33) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 333) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary135_verified hl hr p).trans (by norm_num)

def ordinary136 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 1, 8], .window [0, 2, 7], .window [1, 3, 5], .window [3, 3, 3], .window [0, 1, 11, 12, 12], .window [0, 6, 9, 9, 12], .window [1, 8, 8, 9, 10], .window [2, 5, 8, 10, 11], .window [3, 6, 6, 10, 11], .window [4, 4, 7, 9, 12], .window [6, 6, 6, 6, 12], .window [6, 6, 6, 9, 9], .upper]
  weights := ![(13 / 70), (1 / 2), (1 / 2), (11 / 210), (11 / 70), (11 / 70), (11 / 70), (1 / 2), (12 / 35), (1 / 2), (1 / 35), (1 / 70), (65 / 21)]
  low := (101 / 333)
  high := (175 / 576)

theorem ordinary136_verified : ordinary136.Verified ((1625 / 1728) : ℚ) := by
  decide +kernel

theorem ordinary136_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((101 / 333) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 576) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary136_verified hl hr p).trans (by norm_num)

def ordinary137 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 3, 6], .window [1, 2, 6], .window [3, 3, 3], .window [1, 2, 10, 11, 12], .window [2, 4, 7, 11, 12], .window [2, 4, 8, 10, 12], .window [4, 5, 7, 10, 10], .window [4, 6, 7, 7, 12], .window [4, 6, 7, 8, 11], .window [5, 5, 6, 9, 11], .window [5, 7, 7, 8, 9], .window [9, 9, 9, 9, 9, 9, 9], .upper]
  weights := ![(8 / 13), (5 / 13), (3 / 26), (8 / 39), (7 / 26), (9 / 26), (7 / 26), (3 / 13), (3 / 26), (1 / 26), (9 / 26), (1 / 13), (15 / 182), (65 / 21)]
  low := (175 / 576)
  high := (757 / 2475)

theorem ordinary137_verified : ordinary137.Verified ((9841 / 10395) : ℚ) := by
  decide +kernel

theorem ordinary137_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((175 / 576) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((757 / 2475) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary137_verified hl hr p).trans (by norm_num)

def ordinary138 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 3, 6], .window [1, 2, 6], .window [3, 3, 3], .window [1, 2, 10, 11, 12], .window [1, 7, 7, 9, 12], .window [2, 4, 7, 11, 12], .window [2, 5, 8, 10, 11], .window [4, 5, 6, 9, 12], .window [4, 5, 7, 10, 10], .window [4, 7, 7, 8, 10], .window [5, 6, 7, 7, 11], .window [9, 9, 9, 9, 9, 9, 9], .upper]
  weights := ![(8 / 13), (5 / 13), (3 / 26), (8 / 39), (3 / 13), (1 / 26), (9 / 26), (4 / 13), (5 / 13), (5 / 26), (1 / 13), (3 / 26), (15 / 182), (65 / 21)]
  low := (757 / 2475)
  high := (23 / 75)

theorem ordinary138_verified : ordinary138.Verified ((299 / 315) : ℚ) := by
  decide +kernel

theorem ordinary138_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((757 / 2475) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 75) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary138_verified hl hr p).trans (by norm_num)

def ordinary139 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 2, 7], .window [0, 4, 5], .window [1, 2, 6], .window [3, 3, 3], .window [0, 6, 8, 11, 12, 12], .window [1, 4, 10, 11, 11, 12], .window [1, 5, 9, 11, 11, 12], .window [3, 5, 10, 10, 10, 11], .window [4, 5, 9, 9, 10, 12], .window [4, 7, 8, 8, 10, 12], .window [4, 8, 8, 9, 9, 11], .window [5, 6, 7, 9, 10, 12], .upper]
  weights := ![(11 / 93), (27 / 62), (73 / 186), (35 / 62), (19 / 62), (5 / 93), (17 / 93), (25 / 186), (5 / 62), (1 / 93), (17 / 93), (43 / 186), (71 / 186), (286 / 93)]
  low := (23 / 75)
  high := (83 / 270)

theorem ordinary139_verified : ordinary139.Verified ((11869 / 12555) : ℚ) := by
  decide +kernel

theorem ordinary139_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((23 / 75) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 270) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary139_verified hl hr p).trans (by norm_num)

def ordinary140 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 0, 9], .window [0, 4, 5], .window [1, 1, 7], .window [2, 2, 5], .window [3, 3, 3], .window [2, 4, 10, 11, 11, 11], .window [3, 5, 5, 12, 12, 12], .window [3, 6, 8, 10, 11, 11], .window [4, 6, 7, 8, 12, 12], .window [4, 6, 8, 9, 10, 12], .window [6, 6, 6, 9, 10, 12], .window [6, 7, 8, 8, 10, 10], .window [6, 7, 9, 9, 9, 9], .upper]
  weights := ![(126 / 403), (151 / 403), (1 / 2), (163 / 403), (545 / 2418), (77 / 403), (89 / 806), (86 / 403), (343 / 1612), (357 / 1612), (35 / 1612), (71 / 403), (179 / 1612), (286 / 93)]
  low := (83 / 270)
  high := (397 / 1287)

theorem ordinary140_verified : ordinary140.Verified ((794 / 837) : ℚ) := by
  decide +kernel

theorem ordinary140_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((83 / 270) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((397 / 1287) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary140_verified hl hr p).trans (by norm_num)

def ordinary141 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 2, 7], .window [1, 2, 6], .window [1, 4, 4], .window [2, 3, 4], .window [3, 4, 8, 10, 12, 12], .window [3, 4, 8, 11, 11, 12], .window [3, 6, 9, 10, 10, 11], .window [3, 7, 7, 10, 11, 11], .window [4, 5, 9, 10, 10, 11], .window [5, 5, 6, 9, 12, 12], .window [6, 7, 7, 8, 10, 11], .window [7, 7, 8, 9, 9, 9], .upper]
  weights := ![(191 / 279), (88 / 279), (17 / 93), (37 / 279), (140 / 279), (1 / 279), (1 / 9), (15 / 62), (79 / 558), (11 / 93), (41 / 93), (25 / 186), (37 / 558), (286 / 93)]
  low := (397 / 1287)
  high := (25 / 81)

theorem ordinary141_verified : ordinary141.Verified ((7150 / 7533) : ℚ) := by
  decide +kernel

theorem ordinary141_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((397 / 1287) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary141_verified hl hr p).trans (by norm_num)

def ordinary142 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 2, 7], .window [0, 3, 6], .window [1, 2, 6], .window [1, 4, 4], .window [2, 3, 4], .window [3, 7, 9, 10, 11, 11, 11], .window [4, 6, 9, 9, 10, 12, 12], .window [5, 5, 8, 10, 10, 12, 12], .window [5, 5, 9, 9, 11, 11, 12], .window [5, 7, 7, 10, 10, 11, 12], .window [7, 7, 8, 9, 9, 11, 11], .window [7, 7, 9, 9, 10, 10, 10], .upper]
  weights := ![(286 / 861), (118 / 861), (457 / 861), (359 / 861), (72 / 287), (128 / 287), (20 / 861), (15 / 287), (605 / 1722), (30 / 287), (76 / 861), (545 / 1722), (13 / 861), (377 / 123)]
  low := (25 / 81)
  high := (64 / 207)

theorem ordinary142_verified : ordinary142.Verified ((24128 / 25461) : ℚ) := by
  decide +kernel

theorem ordinary142_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((25 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 207) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary142_verified hl hr p).trans (by norm_num)

def ordinary143 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 2, 10, 10], .window [0, 3, 7, 12], .window [0, 5, 8, 9], .window [1, 4, 6, 11], .window [1, 5, 7, 9], .window [1, 6, 7, 8], .window [2, 2, 6, 12], .window [3, 3, 4, 12], .window [3, 4, 6, 9], .window [4, 4, 4, 10], .window [2, 6, 8, 10, 12, 12, 12], .window [2, 8, 8, 11, 11, 11, 11], .window [5, 5, 8, 11, 11, 11, 11], .upper]
  weights := ![(307 / 752), (139 / 564), (779 / 2256), (139 / 564), (1067 / 2256), (211 / 752), (229 / 1128), (215 / 752), (205 / 1128), (215 / 2256), (199 / 2256), (55 / 564), (205 / 2256), (143 / 47)]
  low := (64 / 207)
  high := (277 / 891)

theorem ordinary143_verified : ordinary143.Verified ((3601 / 3807) : ℚ) := by
  decide +kernel

theorem ordinary143_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((64 / 207) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((277 / 891) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary143_verified hl hr p).trans (by norm_num)

def ordinary144 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 9, 12], .window [0, 1, 10, 11], .window [0, 3, 7, 12], .window [0, 3, 8, 11], .window [1, 2, 8, 11], .window [1, 3, 6, 12], .window [1, 3, 8, 10], .window [2, 4, 6, 10], .window [2, 6, 7, 7], .window [3, 5, 5, 9], .window [4, 5, 5, 8], .window [2, 9, 9, 9, 10, 11, 12], .window [4, 4, 9, 11, 11, 11, 12], .upper]
  weights := ![(111 / 376), (10 / 47), (19 / 94), (109 / 376), (15 / 376), (85 / 376), (85 / 376), (3 / 8), (75 / 188), (21 / 376), (167 / 376), (35 / 188), (17 / 188), (143 / 47)]
  low := (277 / 891)
  high := (101 / 324)

theorem ordinary144_verified : ordinary144.Verified ((14443 / 15228) : ℚ) := by
  decide +kernel

theorem ordinary144_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((277 / 891) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 324) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary144_verified hl hr p).trans (by norm_num)

def ordinary145 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 1, 8], .window [0, 0, 11, 11], .window [1, 1, 10, 10], .window [3, 4, 6, 9], .window [3, 5, 6, 8], .window [4, 4, 5, 9], .window [0, 4, 8, 11, 12], .window [1, 1, 11, 11, 11], .window [1, 7, 7, 10, 10], .window [2, 2, 7, 12, 12], .window [2, 7, 8, 8, 10], .window [4, 5, 8, 9, 9], .upper]
  weights := ![(7 / 45), (337 / 810), (20 / 81), (161 / 405), (244 / 405), (26 / 135), (1 / 81), (7 / 135), (20 / 81), (40 / 81), (1 / 81), (83 / 405), (91 / 30)]
  low := (101 / 324)
  high := (107 / 342)

theorem ordinary145_verified : ordinary145.Verified ((9737 / 10260) : ℚ) := by
  decide +kernel

theorem ordinary145_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((101 / 324) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((107 / 342) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary145_verified hl hr p).trans (by norm_num)

def ordinary146 : OrdinaryCertificate 14 13 where
  rows := ![.window [1, 1, 7], .window [0, 0, 10, 12], .window [0, 0, 11, 11], .window [2, 2, 9, 9], .window [3, 3, 8, 8], .window [3, 4, 5, 10], .window [4, 4, 6, 8], .window [1, 1, 10, 11, 12], .window [2, 2, 7, 12, 12], .window [3, 4, 5, 11, 12], .window [3, 6, 7, 9, 10], .window [5, 6, 7, 8, 9], .window [6, 6, 6, 6, 11], .upper]
  weights := ![(13 / 50), (29 / 150), (23 / 75), (19 / 75), (9 / 50), (1 / 2), (16 / 75), (6 / 25), (37 / 150), (11 / 150), (1 / 15), (32 / 75), (11 / 150), (91 / 30)]
  low := (107 / 342)
  high := (46 / 147)

theorem ordinary146_verified : ordinary146.Verified ((299 / 315) : ℚ) := by
  decide +kernel

theorem ordinary146_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((107 / 342) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 147) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary146_verified hl hr p).trans (by norm_num)

def ordinary147 : OrdinaryCertificate 13 13 where
  rows := ![.window [0, 2, 7], .window [1, 1, 7], .window [0, 1, 9, 12], .window [0, 1, 10, 11], .window [0, 2, 9, 11], .window [2, 6, 6, 8], .window [3, 4, 5, 10], .window [3, 4, 7, 8], .window [1, 2, 9, 11, 12], .window [5, 6, 7, 8, 9], .window [6, 6, 6, 7, 10], .window [2, 5, 5, 12, 12, 12], .upper]
  weights := ![(1 / 15), (1 / 36), (13 / 60), (4 / 9), (49 / 180), (19 / 90), (79 / 180), (101 / 180), (17 / 60), (41 / 180), (7 / 60), (1 / 6), (91 / 30)]
  low := (46 / 147)
  high := (31 / 99)

theorem ordinary147_verified : ordinary147.Verified ((2821 / 2970) : ℚ) := by
  decide +kernel

theorem ordinary147_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((46 / 147) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((31 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary147_verified hl hr p).trans (by norm_num)

def ordinary148 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 0, 9], .window [1, 6, 7, 8], .window [2, 5, 5, 10], .window [3, 4, 6, 9], .window [3, 4, 7, 8], .window [1, 2, 9, 11, 12], .window [1, 2, 10, 11, 11], .window [1, 4, 6, 12, 12], .window [2, 3, 6, 12, 12], .window [4, 5, 8, 8, 10], .window [0, 7, 9, 10, 11, 11], .window [2, 7, 7, 10, 10, 12], .window [3, 5, 7, 9, 12, 12], .upper]
  weights := ![(197 / 420), (51 / 140), (157 / 420), (25 / 84), (57 / 140), (1 / 30), (59 / 140), (19 / 105), (11 / 70), (4 / 35), (13 / 210), (1 / 70), (29 / 210), (91 / 30)]
  low := (31 / 99)
  high := (175 / 558)

theorem ordinary148_verified : ordinary148.Verified ((3185 / 3348) : ℚ) := by
  decide +kernel

theorem ordinary148_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((31 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 558) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary148_verified hl hr p).trans (by norm_num)

def ordinary149 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 1, 8], .window [0, 2, 7], .window [0, 1, 9, 12], .window [0, 2, 9, 11], .window [1, 2, 9, 10], .window [2, 4, 7, 9], .window [3, 4, 5, 10], .window [4, 6, 6, 6], .window [1, 1, 11, 11, 11], .window [2, 2, 7, 12, 12], .window [3, 6, 7, 8, 11], .window [4, 6, 7, 8, 10], .window [5, 5, 5, 8, 12], .endpointHigh 12 29]
  weights := ![(1247 / 5776), (1505 / 11552), (4233 / 11552), (415 / 1444), (2695 / 11552), (163 / 1444), (6515 / 11552), (1391 / 11552), (1065 / 11552), (341 / 2888), (5037 / 11552), (1171 / 5776), (1679 / 11552), (91 / 361)]
  low := (175 / 558)
  high := (905 / 2871)

theorem ordinary149_verified : ordinary149.Verified ((89999 / 94221) : ℚ) := by
  decide +kernel

theorem ordinary149_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((175 / 558) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((905 / 2871) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary149_verified hl hr p).trans (by norm_num)

def ordinary150 : OrdinaryCertificate 14 13 where
  rows := ![.window [0, 0, 9], .window [1, 1, 7], .window [3, 3, 3], .window [1, 2, 9, 10], .window [2, 4, 7, 9], .window [2, 4, 8, 8], .window [3, 4, 5, 10], .window [4, 6, 6, 6], .window [5, 5, 5, 7], .window [0, 7, 8, 9, 11], .window [5, 6, 6, 8, 10], .window [2, 2, 11, 11, 11, 11], .span 12, .endpointLow 12 29]
  weights := ![(16 / 39), (6 / 13), (7 / 39), (1 / 13), (1 / 3), (7 / 39), (6 / 13), (1 / 39), (1 / 39), (7 / 39), (6 / 13), (8 / 39), (1 / 6), (5 / 6)]
  low := (905 / 2871)
  high := (37 / 117)

theorem ordinary150_verified : ordinary150.Verified ((1493 / 1566) : ℚ) := by
  decide +kernel

theorem ordinary150_upper {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((905 / 2871) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary150_verified hl hr p).trans (by norm_num)

def ordinaryLayer13Grid : OrdinaryGrid 30 13 where
  boundary := ![(37 / 126), (53 / 180), (175 / 594), (23 / 78), (101 / 342), (8 / 27), (323 / 1089), (313 / 1053), (35 / 117), (683 / 2277), (3 / 10), (46 / 153), (461 / 1530), (239 / 792), (10 / 33), (101 / 333), (175 / 576), (757 / 2475), (23 / 75), (83 / 270), (397 / 1287), (25 / 81), (64 / 207), (277 / 891), (101 / 324), (107 / 342), (46 / 147), (31 / 99), (175 / 558), (905 / 2871), (37 / 117)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary121_upper hl hr p
    · exact ordinary122_upper hl hr p
    · exact ordinary123_upper hl hr p
    · exact ordinary124_upper hl hr p
    · exact ordinary125_upper hl hr p
    · exact ordinary126_upper hl hr p
    · exact ordinary127_upper hl hr p
    · exact ordinary128_upper hl hr p
    · exact ordinary129_upper hl hr p
    · exact ordinary130_upper hl hr p
    · exact ordinary131_upper hl hr p
    · exact ordinary132_upper hl hr p
    · exact ordinary133_upper hl hr p
    · exact ordinary134_upper hl hr p
    · exact ordinary135_upper hl hr p
    · exact ordinary136_upper hl hr p
    · exact ordinary137_upper hl hr p
    · exact ordinary138_upper hl hr p
    · exact ordinary139_upper hl hr p
    · exact ordinary140_upper hl hr p
    · exact ordinary141_upper hl hr p
    · exact ordinary142_upper hl hr p
    · exact ordinary143_upper hl hr p
    · exact ordinary144_upper hl hr p
    · exact ordinary145_upper hl hr p
    · exact ordinary146_upper hl hr p
    · exact ordinary147_upper hl hr p
    · exact ordinary148_upper hl hr p
    · exact ordinary149_upper hl hr p
    · exact ordinary150_upper hl hr p


theorem ordinaryLayer13_bound {β : ℝ} {x : Fin 13 → ℝ}
    (hl : (((37 / 126) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer13Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
