import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary208 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 5, 7], .window [1, 3, 8], .window [2, 4, 6], .window [4, 4, 4], .window [1, 8, 10, 10], .window [2, 3, 10, 14], .window [3, 5, 10, 11], .window [3, 7, 9, 10], .window [5, 5, 7, 12], .window [0, 5, 13, 13, 15], .window [0, 7, 12, 12, 15], .window [1, 6, 9, 15, 15], .window [2, 6, 11, 13, 14], .window [2, 9, 11, 12, 12], .window [6, 8, 9, 9, 14], .window [2, 9, 11, 14, 14, 15, 15], .upper]
  weights := ![(428 / 845), (456 / 845), (46 / 845), (799 / 2535), (228 / 845), (101 / 845), (147 / 845), (141 / 845), (43 / 845), (184 / 845), (233 / 845), (161 / 845), (477 / 845), (168 / 845), (161 / 845), (53 / 845), (152 / 39)]
  low := (37 / 153)
  high := (397 / 1638)

theorem ordinary208_verified : ordinary208.Verified ((30172 / 31941) : ℚ) := by
  decide +kernel

theorem ordinary208_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((37 / 153) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((397 / 1638) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary208_verified hl hr p).trans (by norm_num)

def ordinary209 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 5, 7], .window [1, 3, 8], .window [2, 4, 6], .window [4, 4, 4], .window [1, 8, 10, 10], .window [2, 3, 10, 14], .window [3, 5, 10, 11], .window [3, 7, 9, 10], .window [5, 5, 7, 12], .window [0, 5, 13, 13, 15], .window [0, 7, 12, 12, 15], .window [1, 6, 9, 15, 15], .window [2, 6, 11, 13, 14], .window [2, 9, 11, 12, 12], .window [6, 8, 9, 9, 14], .window [2, 9, 11, 14, 14, 15, 15], .upper]
  weights := ![(428 / 845), (456 / 845), (46 / 845), (799 / 2535), (228 / 845), (101 / 845), (147 / 845), (141 / 845), (43 / 845), (184 / 845), (233 / 845), (161 / 845), (477 / 845), (168 / 845), (161 / 845), (53 / 845), (152 / 39)]
  low := (397 / 1638)
  high := (35 / 144)

theorem ordinary209_verified : ordinary209.Verified ((665 / 702) : ℚ) := by
  decide +kernel

theorem ordinary209_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((397 / 1638) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 144) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary209_verified hl hr p).trans (by norm_num)

def ordinary210 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 0, 12], .window [0, 5, 7], .window [1, 2, 9], .window [1, 3, 8], .window [2, 2, 8], .window [2, 3, 7], .window [2, 4, 6], .window [4, 4, 4], .window [1, 9, 13, 13, 14, 14, 15], .window [5, 9, 10, 13, 13, 14, 15], .window [5, 9, 12, 12, 13, 14, 14], .window [5, 10, 10, 11, 13, 15, 15], .window [6, 6, 10, 14, 14, 14, 15], .window [6, 8, 9, 13, 14, 14, 15], .window [9, 10, 10, 11, 12, 12, 15], .window [9, 11, 11, 11, 11, 13, 13], .upper]
  weights := ![(16 / 153), (121 / 153), (77 / 1530), (121 / 153), (7 / 1530), (32 / 153), (373 / 510), (137 / 1530), (27 / 170), (13 / 1530), (43 / 510), (89 / 765), (49 / 1530), (313 / 1530), (278 / 765), (199 / 1530), (592 / 153)]
  low := (35 / 144)
  high := (313 / 1287)

theorem ordinary210_verified : ordinary210.Verified ((185296 / 196911) : ℚ) := by
  decide +kernel

theorem ordinary210_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((35 / 144) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 1287) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary210_verified hl hr p).trans (by norm_num)

def ordinary211 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 0, 12], .window [0, 5, 7], .window [1, 2, 9], .window [1, 3, 8], .window [2, 2, 8], .window [2, 3, 7], .window [2, 4, 6], .window [4, 4, 4], .window [1, 9, 13, 13, 14, 14, 15], .window [5, 9, 10, 13, 13, 14, 15], .window [5, 9, 12, 12, 13, 14, 14], .window [5, 10, 10, 11, 13, 15, 15], .window [6, 6, 10, 14, 14, 14, 15], .window [6, 8, 9, 13, 14, 14, 15], .window [9, 10, 10, 11, 12, 12, 15], .window [9, 11, 11, 11, 11, 13, 13], .upper]
  weights := ![(16 / 153), (121 / 153), (77 / 1530), (121 / 153), (7 / 1530), (32 / 153), (373 / 510), (137 / 1530), (27 / 170), (13 / 1530), (43 / 510), (89 / 765), (49 / 1530), (313 / 1530), (278 / 765), (199 / 1530), (592 / 153)]
  low := (313 / 1287)
  high := (46 / 189)

theorem ordinary211_verified : ordinary211.Verified ((27232 / 28917) : ℚ) := by
  decide +kernel

theorem ordinary211_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((313 / 1287) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 189) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary211_verified hl hr p).trans (by norm_num)

def ordinary212 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 11], .window [0, 2, 10], .window [1, 3, 8], .window [1, 5, 6], .window [2, 4, 6], .window [3, 4, 5], .window [4, 4, 4], .window [2, 3, 13, 14, 15, 15], .window [2, 8, 8, 14, 15, 15], .window [3, 6, 12, 13, 14, 14], .window [5, 6, 10, 11, 15, 15], .window [5, 7, 9, 12, 14, 15], .window [6, 9, 10, 11, 12, 14], .window [7, 7, 8, 12, 14, 14], .window [7, 7, 9, 11, 14, 14], .window [7, 8, 9, 12, 13, 13], .upper]
  weights := ![(58 / 133), (75 / 133), (137 / 266), (13 / 266), (52 / 133), (13 / 38), (71 / 798), (5 / 266), (1 / 38), (33 / 266), (40 / 133), (41 / 133), (18 / 133), (1 / 266), (17 / 133), (3 / 7), (220 / 57)]
  low := (46 / 189)
  high := (101 / 414)

theorem ordinary212_verified : ordinary212.Verified ((11110 / 11799) : ℚ) := by
  decide +kernel

theorem ordinary212_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((46 / 189) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 414) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary212_verified hl hr p).trans (by norm_num)

def ordinary213 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 11], .window [1, 3, 8], .window [2, 3, 7], .window [4, 4, 4], .window [0, 3, 13, 14, 15], .window [0, 6, 9, 15, 15], .window [1, 2, 12, 15, 15], .window [2, 7, 10, 13, 13], .window [2, 8, 11, 12, 12], .window [4, 6, 9, 12, 14], .window [5, 5, 10, 11, 14], .window [5, 6, 7, 13, 14], .window [5, 6, 8, 12, 14], .window [5, 7, 9, 10, 14], .window [6, 7, 10, 10, 12], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(14 / 31), (83 / 155), (53 / 155), (42 / 155), (19 / 155), (66 / 155), (2 / 155), (63 / 155), (37 / 155), (29 / 155), (48 / 155), (2 / 31), (7 / 31), (14 / 155), (3 / 31), (46 / 775), (96 / 25)]
  low := (101 / 414)
  high := (277 / 1134)

theorem ordinary213_verified : ordinary213.Verified ((4432 / 4725) : ℚ) := by
  decide +kernel

theorem ordinary213_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((101 / 414) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((277 / 1134) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary213_verified hl hr p).trans (by norm_num)

def ordinary214 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 5, 7], .window [1, 5, 6], .window [2, 3, 7], .window [4, 4, 4], .window [0, 1, 14, 15, 15], .window [0, 3, 12, 15, 15], .window [0, 8, 10, 13, 14], .window [1, 7, 11, 13, 13], .window [2, 3, 13, 13, 14], .window [2, 8, 11, 12, 12], .window [3, 6, 9, 13, 14], .window [3, 8, 10, 11, 13], .window [5, 6, 6, 13, 15], .window [5, 6, 10, 10, 14], .window [6, 6, 9, 10, 14], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(28 / 75), (31 / 75), (12 / 25), (1 / 3), (11 / 25), (1 / 25), (11 / 75), (11 / 75), (1 / 25), (12 / 25), (1 / 15), (28 / 75), (1 / 25), (13 / 75), (2 / 15), (4 / 25), (96 / 25)]
  low := (277 / 1134)
  high := (11 / 45)

theorem ordinary214_verified : ordinary214.Verified ((352 / 375) : ℚ) := by
  decide +kernel

theorem ordinary214_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((277 / 1134) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((11 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary214_verified hl hr p).trans (by norm_num)

def ordinary215 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 11], .window [1, 3, 8], .window [2, 3, 7], .window [4, 4, 4], .window [0, 3, 13, 14, 15], .window [0, 6, 9, 15, 15], .window [1, 2, 12, 15, 15], .window [2, 7, 10, 13, 13], .window [2, 8, 11, 12, 12], .window [4, 6, 9, 12, 14], .window [5, 5, 10, 11, 14], .window [5, 6, 7, 13, 14], .window [5, 6, 8, 12, 14], .window [5, 7, 9, 10, 14], .window [6, 7, 10, 10, 12], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(14 / 31), (83 / 155), (53 / 155), (42 / 155), (19 / 155), (66 / 155), (2 / 155), (63 / 155), (37 / 155), (29 / 155), (48 / 155), (2 / 31), (7 / 31), (14 / 155), (3 / 31), (46 / 775), (96 / 25)]
  low := (11 / 45)
  high := (64 / 261)

theorem ordinary215_verified : ordinary215.Verified ((2048 / 2175) : ℚ) := by
  decide +kernel

theorem ordinary215_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((11 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 261) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary215_verified hl hr p).trans (by norm_num)

def ordinary216 : OrdinaryCertificate 12 16 where
  rows := ![.window [0, 1, 12, 15], .window [0, 4, 11, 13], .window [2, 4, 8, 14], .window [2, 6, 6, 14], .window [2, 8, 8, 10], .window [3, 5, 9, 11], .window [7, 7, 7, 7], .window [1, 6, 12, 13, 13], .window [3, 4, 10, 13, 15], .window [5, 6, 10, 10, 14], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 20), (19 / 5)]
  low := (64 / 261)
  high := (53 / 216)

theorem ordinary216_verified : ordinary216.Verified ((1007 / 1080) : ℚ) := by
  decide +kernel

theorem ordinary216_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((64 / 261) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 216) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary216_verified hl hr p).trans (by norm_num)

def ordinary217 : OrdinaryCertificate 12 16 where
  rows := ![.window [0, 1, 12, 15], .window [0, 4, 11, 13], .window [2, 4, 8, 14], .window [2, 6, 6, 14], .window [2, 8, 8, 10], .window [3, 5, 9, 11], .window [7, 7, 7, 7], .window [1, 6, 12, 13, 13], .window [3, 4, 10, 13, 15], .window [5, 6, 10, 10, 14], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 20), (19 / 5)]
  low := (53 / 216)
  high := (31 / 126)

theorem ordinary217_verified : ordinary217.Verified ((589 / 630) : ℚ) := by
  decide +kernel

theorem ordinary217_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((53 / 216) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((31 / 126) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary217_verified hl hr p).trans (by norm_num)

def ordinary218 : OrdinaryCertificate 12 16 where
  rows := ![.window [0, 1, 12, 15], .window [0, 4, 11, 13], .window [2, 4, 8, 14], .window [2, 6, 6, 14], .window [2, 8, 8, 10], .window [3, 5, 9, 11], .window [7, 7, 7, 7], .window [1, 6, 12, 13, 13], .window [3, 4, 10, 13, 15], .window [5, 6, 10, 10, 14], .window [9, 9, 9, 9, 9], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (3 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 20), (19 / 5)]
  low := (31 / 126)
  high := (175 / 711)

theorem ordinary218_verified : ordinary218.Verified ((665 / 711) : ℚ) := by
  decide +kernel

theorem ordinary218_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((31 / 126) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 711) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary218_verified hl hr p).trans (by norm_num)

def ordinary219 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 13, 14], .window [0, 2, 12, 14], .window [0, 4, 9, 15], .window [0, 8, 10, 10], .window [1, 5, 11, 11], .window [1, 6, 9, 12], .window [2, 3, 10, 13], .window [2, 4, 8, 14], .window [3, 4, 8, 13], .window [3, 5, 6, 14], .window [3, 8, 8, 9], .window [5, 5, 6, 12], .window [7, 7, 7, 7], .window [2, 10, 11, 11, 14, 15, 15], .window [3, 8, 11, 11, 15, 15, 15], .window [6, 8, 8, 11, 15, 15, 15], .upper]
  weights := ![(307 / 1276), (19 / 116), (257 / 638), (123 / 638), (299 / 1276), (335 / 638), (245 / 638), (283 / 1276), (479 / 1276), (183 / 1276), (23 / 319), (397 / 1276), (1 / 4), (147 / 638), (8 / 319), (13 / 638), (110 / 29)]
  low := (175 / 711)
  high := (23 / 93)

theorem ordinary219_verified : ordinary219.Verified ((2530 / 2697) : ℚ) := by
  decide +kernel

theorem ordinary219_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((175 / 711) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 93) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary219_verified hl hr p).trans (by norm_num)

def ordinary220 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 3, 10, 15], .window [0, 4, 9, 15], .window [0, 6, 8, 14], .window [1, 3, 9, 15], .window [1, 6, 10, 11], .window [2, 3, 11, 12], .window [2, 5, 8, 13], .window [2, 5, 9, 12], .window [4, 4, 6, 14], .window [4, 4, 8, 12], .window [4, 5, 7, 12], .window [4, 7, 8, 9], .window [7, 7, 7, 7], .window [1, 10, 12, 12, 13, 13], .window [4, 5, 11, 13, 14, 14], .window [5, 6, 9, 12, 14, 15], .upper]
  weights := ![(48 / 133), (34 / 133), (51 / 133), (48 / 133), (64 / 133), (37 / 133), (59 / 133), (37 / 133), (15 / 133), (12 / 133), (2 / 133), (11 / 133), (30 / 133), (3 / 19), (32 / 133), (3 / 133), (72 / 19)]
  low := (23 / 93)
  high := (905 / 3654)

theorem ordinary220_verified : ordinary220.Verified ((3620 / 3857) : ℚ) := by
  decide +kernel

theorem ordinary220_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((23 / 93) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((905 / 3654) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary220_verified hl hr p).trans (by norm_num)

def ordinary221 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 3, 10, 15], .window [0, 4, 9, 15], .window [0, 6, 8, 14], .window [1, 3, 9, 15], .window [1, 6, 10, 11], .window [2, 3, 11, 12], .window [2, 5, 8, 13], .window [2, 5, 9, 12], .window [4, 4, 6, 14], .window [4, 4, 8, 12], .window [4, 5, 7, 12], .window [4, 7, 8, 9], .window [7, 7, 7, 7], .window [1, 10, 12, 12, 13, 13], .window [4, 5, 11, 13, 14, 14], .window [5, 6, 9, 12, 14, 15], .upper]
  weights := ![(48 / 133), (34 / 133), (51 / 133), (48 / 133), (64 / 133), (37 / 133), (59 / 133), (37 / 133), (15 / 133), (12 / 133), (2 / 133), (11 / 133), (30 / 133), (3 / 19), (32 / 133), (3 / 133), (72 / 19)]
  low := (905 / 3654)
  high := (29 / 117)

theorem ordinary221_verified : ordinary221.Verified ((232 / 247) : ℚ) := by
  decide +kernel

theorem ordinary221_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((905 / 3654) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary221_verified hl hr p).trans (by norm_num)

def ordinary222 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 3, 10, 15], .window [0, 4, 9, 15], .window [0, 6, 8, 14], .window [1, 3, 9, 15], .window [1, 6, 10, 11], .window [2, 3, 11, 12], .window [2, 5, 8, 13], .window [2, 5, 9, 12], .window [4, 4, 6, 14], .window [4, 4, 8, 12], .window [4, 5, 7, 12], .window [4, 7, 8, 9], .window [7, 7, 7, 7], .window [1, 10, 12, 12, 13, 13], .window [4, 5, 11, 13, 14, 14], .window [5, 6, 9, 12, 14, 15], .upper]
  weights := ![(48 / 133), (34 / 133), (51 / 133), (48 / 133), (64 / 133), (37 / 133), (59 / 133), (37 / 133), (15 / 133), (12 / 133), (2 / 133), (11 / 133), (30 / 133), (3 / 19), (32 / 133), (3 / 133), (72 / 19)]
  low := (29 / 117)
  high := (157 / 630)

theorem ordinary222_verified : ordinary222.Verified ((628 / 665) : ℚ) := by
  decide +kernel

theorem ordinary222_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((29 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((157 / 630) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary222_verified hl hr p).trans (by norm_num)

def ordinary223 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 3, 10, 15], .window [0, 4, 9, 15], .window [0, 6, 8, 14], .window [1, 3, 9, 15], .window [1, 6, 10, 11], .window [2, 3, 11, 12], .window [2, 5, 8, 13], .window [2, 5, 9, 12], .window [4, 4, 6, 14], .window [4, 4, 8, 12], .window [4, 5, 7, 12], .window [4, 7, 8, 9], .window [7, 7, 7, 7], .window [1, 10, 12, 12, 13, 13], .window [4, 5, 11, 13, 14, 14], .window [5, 6, 9, 12, 14, 15], .upper]
  weights := ![(48 / 133), (34 / 133), (51 / 133), (48 / 133), (64 / 133), (37 / 133), (59 / 133), (37 / 133), (15 / 133), (12 / 133), (2 / 133), (11 / 133), (30 / 133), (3 / 19), (32 / 133), (3 / 133), (72 / 19)]
  low := (157 / 630)
  high := (175 / 702)

theorem ordinary223_verified : ordinary223.Verified ((700 / 741) : ℚ) := by
  decide +kernel

theorem ordinary223_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((157 / 630) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 702) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary223_verified hl hr p).trans (by norm_num)

def ordinary224 : OrdinaryCertificate 16 16 where
  rows := ![.window [0, 3, 11, 14], .window [0, 4, 11, 13], .window [0, 5, 9, 14], .window [0, 6, 8, 14], .window [1, 2, 10, 15], .window [1, 4, 9, 14], .window [1, 6, 9, 12], .window [2, 4, 10, 12], .window [3, 4, 8, 13], .window [3, 5, 8, 12], .window [4, 4, 9, 11], .window [5, 6, 6, 11], .window [7, 7, 7, 7], .window [3, 9, 9, 13, 14, 14, 15], .window [8, 9, 9, 11, 13, 13, 14], .upper]
  weights := ![(9 / 112), (59 / 112), (17 / 112), (27 / 112), (87 / 112), (1 / 56), (23 / 112), (25 / 112), (1 / 8), (4 / 7), (3 / 56), (31 / 112), (1 / 4), (25 / 112), (1 / 16), (53 / 14)]
  low := (175 / 702)
  high := (101 / 405)

theorem ordinary224_verified : ordinary224.Verified ((5353 / 5670) : ℚ) := by
  decide +kernel

theorem ordinary224_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((175 / 702) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 405) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary224_verified hl hr p).trans (by norm_num)

def ordinary225 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 2, 10], .window [4, 4, 4], .window [0, 3, 12, 13], .window [0, 6, 11, 11], .window [1, 5, 10, 12], .window [2, 6, 10, 10], .window [3, 6, 9, 10], .window [5, 6, 8, 9], .window [7, 7, 7, 7], .window [0, 1, 14, 14, 15], .window [0, 7, 12, 12, 13], .window [1, 8, 9, 13, 13], .window [1, 8, 11, 12, 12], .window [2, 3, 10, 14, 15], .window [2, 3, 11, 13, 15], .window [2, 5, 11, 12, 14], .upper]
  weights := ![(19 / 72), (1 / 3), (1 / 6), (1 / 6), (7 / 24), (1 / 72), (13 / 72), (23 / 36), (17 / 72), (25 / 72), (1 / 18), (13 / 72), (13 / 72), (17 / 72), (5 / 12), (5 / 72), (34 / 9)]
  low := (101 / 405)
  high := (1 / 4)

theorem ordinary225_verified : ordinary225.Verified ((17 / 18) : ℚ) := by
  decide +kernel

theorem ordinary225_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((101 / 405) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((1 / 4) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary225_verified hl hr p).trans (by norm_num)

def ordinary226 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [0, 2, 9], .window [2, 3, 6], .window [2, 4, 5], .window [0, 1, 13, 15, 15], .window [1, 6, 9, 14, 14], .window [2, 3, 12, 12, 15], .window [2, 4, 10, 14, 14], .window [2, 8, 8, 11, 15], .window [3, 7, 8, 13, 13], .window [4, 6, 8, 12, 14], .window [4, 7, 9, 9, 15], .window [5, 5, 11, 11, 12], .window [2, 10, 10, 13, 13, 14, 15], .window [5, 8, 8, 13, 14, 14, 15], .window [7, 7, 8, 12, 14, 14, 15], .upper]
  weights := ![(7190 / 9163), (576 / 9163), (10575 / 18326), (604 / 9163), (127 / 833), (576 / 9163), (394 / 9163), (114 / 833), (688 / 9163), (633 / 1666), (6599 / 18326), (8011 / 18326), (8475 / 18326), (719 / 18326), (12 / 1309), (838 / 9163), (288 / 77)]
  low := (1 / 4)
  high := (979 / 3906)

theorem ordinary226_verified : ordinary226.Verified ((1424 / 1519) : ℚ) := by
  decide +kernel

theorem ordinary226_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((1 / 4) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((979 / 3906) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary226_verified hl hr p).trans (by norm_num)

def ordinary227 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [0, 3, 8], .window [1, 2, 8], .window [2, 4, 5], .window [3, 3, 5], .window [0, 4, 12, 14, 14], .window [0, 5, 11, 13, 15], .window [0, 7, 12, 12, 13], .window [2, 9, 9, 10, 14], .window [3, 4, 9, 13, 15], .window [4, 9, 10, 10, 11], .window [5, 6, 6, 13, 14], .window [5, 7, 9, 11, 12], .window [5, 7, 10, 11, 11], .window [6, 6, 7, 10, 15], .window [4, 11, 11, 11, 12, 14, 14], .upper]
  weights := ![(227 / 1617), (227 / 1617), (1390 / 1617), (71 / 1617), (55 / 294), (575 / 1617), (535 / 3234), (641 / 3234), (52 / 539), (785 / 1617), (305 / 3234), (244 / 1617), (5 / 22), (243 / 1078), (1129 / 3234), (67 / 3234), (288 / 77)]
  low := (979 / 3906)
  high := (323 / 1287)

theorem ordinary227_verified : ordinary227.Verified ((10336 / 11011) : ℚ) := by
  decide +kernel

theorem ordinary227_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((979 / 3906) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 1287) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary227_verified hl hr p).trans (by norm_num)

def ordinary228 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 2, 9], .window [0, 3, 8], .window [1, 1, 9], .window [1, 2, 8], .window [0, 4, 11, 14, 15], .window [0, 7, 12, 12, 13], .window [1, 4, 11, 14, 14], .window [3, 6, 6, 14, 15], .window [3, 7, 9, 12, 13], .window [4, 5, 7, 13, 15], .window [4, 5, 10, 10, 15], .window [4, 6, 9, 12, 13], .window [4, 6, 10, 10, 14], .window [5, 5, 9, 11, 14], .window [5, 7, 10, 11, 11], .window [4, 9, 10, 13, 13, 13, 15], .upper]
  weights := ![(41 / 126), (41 / 126), (43 / 693), (85 / 126), (115 / 1386), (41 / 154), (31 / 154), (185 / 462), (190 / 693), (12 / 77), (449 / 1386), (134 / 693), (4 / 693), (25 / 231), (421 / 1386), (17 / 462), (288 / 77)]
  low := (323 / 1287)
  high := (461 / 1836)

theorem ordinary228_verified : ordinary228.Verified ((3688 / 3927) : ℚ) := by
  decide +kernel

theorem ordinary228_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((323 / 1287) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1836) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary228_verified hl hr p).trans (by norm_num)

def ordinary229 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 2, 9], .window [0, 3, 8], .window [1, 1, 9], .window [1, 2, 8], .window [0, 4, 11, 14, 15], .window [0, 7, 12, 12, 13], .window [1, 4, 11, 14, 14], .window [3, 6, 6, 14, 15], .window [3, 7, 9, 12, 13], .window [4, 5, 7, 13, 15], .window [4, 5, 10, 10, 15], .window [4, 6, 9, 12, 13], .window [4, 6, 10, 10, 14], .window [5, 5, 9, 11, 14], .window [5, 7, 10, 11, 11], .window [4, 9, 10, 13, 13, 13, 15], .upper]
  weights := ![(41 / 126), (41 / 126), (43 / 693), (85 / 126), (115 / 1386), (41 / 154), (31 / 154), (185 / 462), (190 / 693), (12 / 77), (449 / 1386), (134 / 693), (4 / 693), (25 / 231), (421 / 1386), (17 / 462), (288 / 77)]
  low := (461 / 1836)
  high := (46 / 183)

theorem ordinary229_verified : ordinary229.Verified ((4416 / 4697) : ℚ) := by
  decide +kernel

theorem ordinary229_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((461 / 1836) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 183) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary229_verified hl hr p).trans (by norm_num)

def ordinary230 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [0, 2, 9], .window [0, 3, 8], .window [1, 2, 8], .window [1, 3, 7], .window [1, 5, 5], .window [2, 4, 5], .window [3, 4, 12, 13, 14, 14], .window [4, 6, 9, 11, 15, 15], .window [4, 9, 9, 12, 13, 13], .window [4, 10, 10, 10, 11, 15], .window [5, 7, 11, 12, 12, 13], .window [6, 6, 7, 13, 14, 14], .window [6, 6, 9, 12, 13, 14], .window [6, 7, 8, 10, 14, 15], .window [9, 9, 9, 10, 11, 12], .upper]
  weights := ![(7 / 437), (26 / 57), (692 / 1311), (554 / 1311), (394 / 1311), (6 / 23), (53 / 437), (75 / 437), (422 / 1311), (103 / 1311), (134 / 437), (156 / 437), (128 / 437), (28 / 1311), (65 / 1311), (1 / 69), (212 / 57)]
  low := (46 / 183)
  high := (25 / 99)

theorem ordinary230_verified : ordinary230.Verified ((5300 / 5643) : ℚ) := by
  decide +kernel

theorem ordinary230_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((46 / 183) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary230_verified hl hr p).trans (by norm_num)

def ordinary231 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [0, 3, 8], .window [1, 2, 8], .window [1, 5, 5], .window [2, 3, 6], .window [2, 4, 5], .window [3, 4, 4], .window [5, 9, 9, 12, 12, 14, 15], .window [6, 6, 9, 12, 14, 14, 15], .window [6, 6, 11, 13, 13, 13, 14], .window [6, 7, 12, 12, 12, 13, 14], .window [6, 8, 9, 11, 12, 15, 15], .window [6, 9, 9, 12, 13, 13, 14], .window [6, 9, 11, 12, 12, 12, 14], .window [6, 10, 10, 11, 12, 13, 14], .window [7, 7, 9, 11, 13, 14, 15], .upper]
  weights := ![(2501 / 4983), (2482 / 4983), (2621 / 9966), (71 / 302), (2461 / 9966), (74 / 151), (77 / 302), (6 / 151), (203 / 9966), (53 / 3322), (126 / 1661), (2381 / 9966), (823 / 9966), (113 / 3322), (1241 / 4983), (1535 / 3322), (560 / 151)]
  low := (25 / 99)
  high := (683 / 2691)

theorem ordinary231_verified : ordinary231.Verified ((382480 / 406341) : ℚ) := by
  decide +kernel

theorem ordinary231_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((25 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((683 / 2691) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary231_verified hl hr p).trans (by norm_num)

def ordinary232 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [0, 3, 8], .window [0, 5, 6], .window [1, 3, 7], .window [1, 4, 6], .window [2, 2, 7], .window [4, 9, 9, 11, 14, 14, 15], .window [4, 9, 10, 13, 13, 13, 14], .window [5, 5, 10, 12, 14, 15, 15], .window [5, 7, 12, 12, 13, 13, 14], .window [5, 8, 10, 11, 13, 14, 15], .window [6, 7, 10, 11, 12, 15, 15], .window [7, 7, 10, 11, 12, 14, 15], .window [9, 9, 10, 11, 11, 13, 13], .window [9, 9, 10, 11, 12, 12, 13], .window [10, 10, 10, 11, 11, 11, 13], .upper]
  weights := ![(3 / 302), (999 / 1208), (197 / 1208), (209 / 1208), (987 / 1208), (1 / 2), (383 / 2416), (59 / 2416), (325 / 1208), (19 / 151), (209 / 1208), (3 / 151), (219 / 2416), (175 / 1208), (891 / 4832), (135 / 4832), (560 / 151)]
  low := (683 / 2691)
  high := (16 / 63)

theorem ordinary232_verified : ordinary232.Verified ((1280 / 1359) : ℚ) := by
  decide +kernel

theorem ordinary232_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((683 / 2691) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((16 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary232_verified hl hr p).trans (by norm_num)

def ordinary233 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 0, 12, 15], .window [1, 2, 9, 15], .window [1, 5, 9, 12], .window [1, 6, 6, 14], .window [2, 2, 11, 12], .window [2, 4, 7, 14], .window [2, 4, 10, 11], .window [3, 5, 6, 13], .window [3, 7, 8, 9], .window [4, 5, 7, 11], .window [4, 5, 8, 10], .window [5, 6, 7, 9], .window [1, 7, 13, 13, 14, 14, 14], .window [1, 10, 11, 12, 13, 14, 15], .window [1, 11, 11, 13, 13, 13, 14], .window [2, 6, 13, 13, 14, 14, 14], .upper]
  weights := ![(1 / 2), (127 / 575), (59 / 575), (7 / 25), (68 / 575), (99 / 575), (201 / 575), (427 / 1150), (723 / 1150), (123 / 1150), (427 / 1150), (11 / 230), (51 / 1150), (321 / 1150), (42 / 575), (12 / 575), (424 / 115)]
  low := (16 / 63)
  high := (55 / 216)

theorem ordinary233_verified : ordinary233.Verified ((583 / 621) : ℚ) := by
  decide +kernel

theorem ordinary233_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((16 / 63) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((55 / 216) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary233_verified hl hr p).trans (by norm_num)

def ordinary234 : OrdinaryCertificate 16 16 where
  rows := ![.window [0, 0, 12, 15], .window [0, 2, 11, 14], .window [0, 3, 9, 15], .window [0, 6, 8, 13], .window [1, 2, 10, 14], .window [1, 5, 10, 11], .window [2, 6, 7, 12], .window [3, 4, 7, 13], .window [3, 7, 8, 9], .window [4, 5, 6, 12], .window [4, 5, 7, 11], .window [1, 10, 11, 12, 13, 14, 15], .window [2, 3, 11, 15, 15, 15, 15], .window [2, 9, 11, 11, 13, 15, 15], .window [3, 8, 13, 13, 13, 13, 13], .upper]
  weights := ![(18 / 115), (74 / 805), (193 / 805), (286 / 805), (571 / 805), (74 / 805), (16 / 805), (74 / 805), (487 / 805), (503 / 805), (228 / 805), (32 / 161), (19 / 805), (25 / 161), (32 / 805), (424 / 115)]
  low := (55 / 216)
  high := (101 / 396)

theorem ordinary234_verified : ordinary234.Verified ((10706 / 11385) : ℚ) := by
  decide +kernel

theorem ordinary234_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((55 / 216) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 396) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary234_verified hl hr p).trans (by norm_num)

def ordinary235 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 0, 11], .window [1, 3, 7], .window [0, 2, 10, 15], .window [0, 4, 9, 14], .window [1, 5, 8, 13], .window [3, 5, 9, 10], .window [4, 5, 6, 12], .window [4, 6, 8, 9], .window [0, 1, 14, 14, 14], .window [0, 3, 12, 14, 14], .window [0, 8, 10, 12, 13], .window [1, 3, 11, 13, 15], .window [1, 6, 9, 12, 15], .window [2, 4, 11, 12, 14], .window [2, 6, 7, 13, 15], .window [5, 8, 9, 10, 11], .upper]
  weights := ![(5 / 148), (81 / 148), (21 / 74), (35 / 148), (11 / 74), (7 / 148), (47 / 148), (27 / 148), (3 / 74), (7 / 37), (27 / 148), (8 / 37), (7 / 148), (39 / 148), (67 / 148), (18 / 37), (136 / 37)]
  low := (101 / 396)
  high := (23 / 90)

theorem ordinary235_verified : ordinary235.Verified ((1564 / 1665) : ℚ) := by
  decide +kernel

theorem ordinary235_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((101 / 396) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 90) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary235_verified hl hr p).trans (by norm_num)

def ordinary236 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 2, 9], .window [1, 4, 6], .window [2, 3, 6], .window [1, 5, 8, 13], .window [3, 5, 7, 12], .window [3, 5, 8, 11], .window [3, 7, 8, 9], .window [4, 5, 8, 10], .window [5, 6, 7, 9], .window [0, 3, 12, 13, 15], .window [0, 7, 11, 12, 13], .window [1, 9, 10, 11, 12], .window [2, 4, 9, 13, 15], .window [0, 9, 10, 11, 14, 15], .window [1, 8, 10, 11, 14, 15], .window [2, 2, 13, 14, 14, 14], .upper]
  weights := ![(93 / 370), (67 / 148), (10 / 37), (6 / 185), (197 / 740), (31 / 740), (43 / 370), (283 / 740), (41 / 148), (113 / 370), (63 / 185), (13 / 148), (61 / 370), (19 / 185), (79 / 185), (29 / 185), (136 / 37)]
  low := (23 / 90)
  high := (175 / 684)

theorem ordinary236_verified : ordinary236.Verified ((5950 / 6327) : ℚ) := by
  decide +kernel

theorem ordinary236_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((23 / 90) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 684) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary236_verified hl hr p).trans (by norm_num)

def ordinary237 : OrdinaryCertificate 17 16 where
  rows := ![.window [0, 1, 10], .window [2, 4, 5], .window [0, 2, 12, 13], .window [0, 3, 11, 13], .window [0, 6, 8, 13], .window [1, 7, 8, 11], .window [2, 6, 9, 10], .window [3, 6, 9, 9], .window [4, 5, 6, 12], .window [3, 7, 9, 10, 14], .window [4, 6, 9, 10, 14], .window [0, 0, 14, 15, 15, 15], .window [2, 3, 12, 13, 14, 15], .window [5, 8, 9, 10, 13, 14], .window [0, 7, 9, 14, 15, 15, 15], .window [0, 8, 10, 12, 15, 15, 15], .upper]
  weights := ![(179 / 592), (225 / 592), (43 / 592), (179 / 592), (7 / 74), (413 / 592), (95 / 592), (1 / 8), (141 / 296), (55 / 296), (85 / 592), (7 / 296), (229 / 592), (85 / 592), (69 / 592), (19 / 296), (136 / 37)]
  low := (175 / 684)
  high := (83 / 324)

theorem ordinary237_verified : ordinary237.Verified ((2822 / 2997) : ℚ) := by
  decide +kernel

theorem ordinary237_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((175 / 684) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 324) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary237_verified hl hr p).trans (by norm_num)

def ordinary238 : OrdinaryCertificate 17 16 where
  rows := ![.window [1, 3, 7], .window [0, 3, 10, 14], .window [0, 7, 8, 12], .window [1, 3, 8, 15], .window [1, 5, 6, 15], .window [2, 4, 9, 12], .window [2, 6, 8, 11], .window [4, 5, 7, 11], .window [5, 6, 7, 9], .window [0, 0, 13, 15, 15], .window [1, 9, 10, 11, 12], .window [2, 3, 10, 13, 15], .window [4, 6, 8, 10, 15], .window [1, 8, 13, 13, 13, 13, 14], .window [1, 9, 11, 12, 13, 14, 15], .window [4, 7, 7, 14, 14, 14, 15], .upper]
  weights := ![(205 / 5254), (3301 / 5254), (1279 / 5254), (475 / 2627), (930 / 2627), (1323 / 2627), (905 / 2627), (2115 / 5254), (1279 / 5254), (337 / 5254), (425 / 2627), (399 / 2627), (305 / 5254), (455 / 2627), (479 / 5254), (94 / 2627), (136 / 37)]
  low := (83 / 324)
  high := (10 / 39)

theorem ordinary238_verified : ordinary238.Verified ((1360 / 1443) : ℚ) := by
  decide +kernel

theorem ordinary238_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((83 / 324) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((10 / 39) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary238_verified hl hr p).trans (by norm_num)

def ordinary239 : OrdinaryCertificate 16 16 where
  rows := ![.window [2, 3, 6], .window [0, 4, 9, 14], .window [0, 5, 10, 12], .window [0, 7, 8, 12], .window [1, 2, 10, 14], .window [1, 3, 8, 15], .window [1, 4, 8, 14], .window [1, 5, 6, 15], .window [4, 4, 7, 12], .window [0, 4, 11, 13, 15], .window [1, 9, 11, 11, 11], .window [4, 4, 9, 13, 13], .window [5, 7, 8, 10, 13], .window [1, 9, 11, 12, 13, 14, 15], .window [4, 4, 7, 15, 15, 15, 15], .span 15]
  weights := ![(7754 / 8895), (1352 / 2965), (2482 / 8895), (608 / 2965), (1141 / 8895), (1141 / 8895), (658 / 8895), (1141 / 8895), (1549 / 8895), (533 / 8895), (1774 / 8895), (5 / 1779), (5272 / 8895), (608 / 1779), (50 / 1779), (136 / 593)]
  low := (10 / 39)
  high := (37 / 144)

theorem ordinary239_verified : ordinary239.Verified ((5032 / 5337) : ℚ) := by
  decide +kernel

theorem ordinary239_upper {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((10 / 39) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 144) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary239_verified hl hr p).trans (by norm_num)

def ordinaryLayer16Grid : OrdinaryGrid 32 16 where
  boundary := ![(37 / 153), (397 / 1638), (35 / 144), (313 / 1287), (46 / 189), (101 / 414), (277 / 1134), (11 / 45), (64 / 261), (53 / 216), (31 / 126), (175 / 711), (23 / 93), (905 / 3654), (29 / 117), (157 / 630), (175 / 702), (101 / 405), (1 / 4), (979 / 3906), (323 / 1287), (461 / 1836), (46 / 183), (25 / 99), (683 / 2691), (16 / 63), (55 / 216), (101 / 396), (23 / 90), (175 / 684), (83 / 324), (10 / 39), (37 / 144)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary208_upper hl hr p
    · exact ordinary209_upper hl hr p
    · exact ordinary210_upper hl hr p
    · exact ordinary211_upper hl hr p
    · exact ordinary212_upper hl hr p
    · exact ordinary213_upper hl hr p
    · exact ordinary214_upper hl hr p
    · exact ordinary215_upper hl hr p
    · exact ordinary216_upper hl hr p
    · exact ordinary217_upper hl hr p
    · exact ordinary218_upper hl hr p
    · exact ordinary219_upper hl hr p
    · exact ordinary220_upper hl hr p
    · exact ordinary221_upper hl hr p
    · exact ordinary222_upper hl hr p
    · exact ordinary223_upper hl hr p
    · exact ordinary224_upper hl hr p
    · exact ordinary225_upper hl hr p
    · exact ordinary226_upper hl hr p
    · exact ordinary227_upper hl hr p
    · exact ordinary228_upper hl hr p
    · exact ordinary229_upper hl hr p
    · exact ordinary230_upper hl hr p
    · exact ordinary231_upper hl hr p
    · exact ordinary232_upper hl hr p
    · exact ordinary233_upper hl hr p
    · exact ordinary234_upper hl hr p
    · exact ordinary235_upper hl hr p
    · exact ordinary236_upper hl hr p
    · exact ordinary237_upper hl hr p
    · exact ordinary238_upper hl hr p
    · exact ordinary239_upper hl hr p


theorem ordinaryLayer16_bound {β : ℝ} {x : Fin 16 → ℝ}
    (hl : (((37 / 153) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 144) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer16Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
