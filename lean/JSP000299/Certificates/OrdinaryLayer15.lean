import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary176 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 3, 7], .window [2, 4, 5], .window [0, 4, 10, 13], .window [0, 7, 9, 11], .window [1, 6, 9, 11], .window [1, 8, 8, 10], .window [2, 4, 9, 12], .window [2, 6, 7, 12], .window [3, 3, 7, 14], .window [5, 5, 6, 11], .window [0, 3, 12, 14, 14], .window [2, 5, 10, 13, 13], .window [3, 6, 8, 12, 14], .window [4, 6, 8, 11, 14], .window [4, 6, 12, 12, 13, 14, 14], .upper]
  weights := ![(12 / 37), (41 / 148), (49 / 148), (31 / 74), (23 / 74), (27 / 74), (10 / 37), (11 / 74), (4 / 37), (31 / 148), (1 / 4), (45 / 148), (31 / 148), (9 / 148), (9 / 148), (135 / 37)]
  low := (37 / 144)
  high := (757 / 2925)

theorem ordinary176_verified : ordinary176.Verified ((2271 / 2405) : ℚ) := by
  decide +kernel

theorem ordinary176_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((37 / 144) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((757 / 2925) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary176_verified hl hr p).trans (by norm_num)

def ordinary177 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 3, 7], .window [2, 4, 5], .window [0, 4, 10, 13], .window [0, 7, 9, 11], .window [1, 6, 9, 11], .window [1, 8, 8, 10], .window [2, 4, 9, 12], .window [2, 6, 7, 12], .window [3, 3, 7, 14], .window [5, 5, 6, 11], .window [0, 3, 12, 14, 14], .window [2, 5, 10, 13, 13], .window [3, 6, 8, 12, 14], .window [4, 6, 8, 11, 14], .window [4, 7, 7, 12, 13], .upper]
  weights := ![(39 / 148), (41 / 148), (49 / 148), (53 / 148), (55 / 148), (27 / 74), (10 / 37), (11 / 74), (4 / 37), (31 / 148), (23 / 74), (45 / 148), (31 / 148), (9 / 148), (9 / 148), (135 / 37)]
  low := (757 / 2925)
  high := (7 / 27)

theorem ordinary177_verified : ordinary177.Verified ((35 / 37) : ℚ) := by
  decide +kernel

theorem ordinary177_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((757 / 2925) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((7 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary177_verified hl hr p).trans (by norm_num)

def ordinary178 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 3, 8], .window [0, 4, 7], .window [0, 5, 6], .window [1, 2, 8], .window [1, 3, 7], .window [1, 4, 6], .window [2, 3, 6], .window [2, 4, 5], .window [2, 6, 12, 13, 13, 14, 14], .window [5, 9, 9, 11, 13, 13, 14], .window [6, 8, 9, 10, 13, 14, 14], .window [6, 10, 11, 11, 11, 12, 13], .window [8, 9, 9, 10, 12, 12, 14], .window [9, 10, 10, 10, 10, 11, 14], .window [9, 10, 10, 10, 10, 12, 13], .upper]
  weights := ![(473 / 1450), (103 / 290), (231 / 725), (194 / 725), (187 / 290), (127 / 1450), (21 / 725), (404 / 725), (106 / 725), (18 / 145), (101 / 725), (81 / 290), (387 / 1450), (11 / 290), (59 / 1450), (105 / 29)]
  low := (7 / 27)
  high := (46 / 177)

theorem ordinary178_verified : ordinary178.Verified ((1610 / 1711) : ℚ) := by
  decide +kernel

theorem ordinary178_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((7 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 177) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary178_verified hl hr p).trans (by norm_num)

def ordinary179 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 10], .window [0, 4, 7], .window [0, 5, 6], .window [1, 2, 8], .window [1, 4, 6], .window [2, 3, 6], .window [3, 3, 5], .window [3, 9, 9, 11, 13, 13], .window [3, 9, 11, 11, 11, 13], .window [4, 7, 8, 12, 13, 14], .window [4, 7, 10, 10, 13, 14], .window [5, 5, 10, 12, 12, 14], .window [5, 7, 7, 11, 14, 14], .window [5, 8, 8, 9, 14, 14], .window [8, 9, 9, 10, 11, 11], .upper]
  weights := ![(271 / 666), (134 / 333), (127 / 666), (29 / 74), (67 / 333), (45 / 74), (7 / 333), (169 / 666), (32 / 333), (13 / 37), (5 / 111), (12 / 37), (67 / 666), (13 / 333), (119 / 666), (65 / 18)]
  low := (46 / 177)
  high := (43 / 165)

theorem ordinary179_verified : ordinary179.Verified ((559 / 594) : ℚ) := by
  decide +kernel

theorem ordinary179_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((46 / 177) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 165) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary179_verified hl hr p).trans (by norm_num)

def ordinary180 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 10], .window [0, 4, 7], .window [0, 5, 6], .window [1, 2, 8], .window [1, 4, 6], .window [2, 3, 6], .window [3, 3, 5], .window [3, 9, 9, 11, 13, 13], .window [3, 9, 11, 11, 11, 13], .window [4, 7, 8, 12, 13, 14], .window [4, 7, 10, 10, 13, 14], .window [5, 5, 10, 12, 12, 14], .window [5, 7, 7, 11, 14, 14], .window [5, 8, 8, 9, 14, 14], .window [8, 9, 9, 10, 11, 11], .upper]
  weights := ![(271 / 666), (134 / 333), (127 / 666), (29 / 74), (67 / 333), (45 / 74), (7 / 333), (169 / 666), (32 / 333), (13 / 37), (5 / 111), (12 / 37), (67 / 666), (13 / 333), (119 / 666), (65 / 18)]
  low := (43 / 165)
  high := (535 / 2052)

theorem ordinary180_verified : ordinary180.Verified ((34775 / 36936) : ℚ) := by
  decide +kernel

theorem ordinary180_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((43 / 165) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((535 / 2052) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary180_verified hl hr p).trans (by norm_num)

def ordinary181 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 10], .window [0, 4, 7], .window [0, 5, 6], .window [1, 2, 8], .window [1, 4, 6], .window [2, 3, 6], .window [3, 3, 5], .window [3, 9, 9, 11, 13, 13], .window [3, 9, 11, 11, 11, 13], .window [4, 7, 8, 12, 13, 14], .window [4, 7, 10, 10, 13, 14], .window [5, 5, 10, 12, 12, 14], .window [5, 7, 7, 11, 14, 14], .window [5, 8, 8, 9, 14, 14], .window [8, 9, 9, 10, 11, 11], .upper]
  weights := ![(271 / 666), (134 / 333), (127 / 666), (29 / 74), (67 / 333), (45 / 74), (7 / 333), (169 / 666), (32 / 333), (13 / 37), (5 / 111), (12 / 37), (67 / 666), (13 / 333), (119 / 666), (65 / 18)]
  low := (535 / 2052)
  high := (101 / 387)

theorem ordinary181_verified : ordinary181.Verified ((6565 / 6966) : ℚ) := by
  decide +kernel

theorem ordinary181_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((535 / 2052) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 387) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary181_verified hl hr p).trans (by norm_num)

def ordinary182 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 9], .window [0, 5, 6], .window [1, 4, 6], .window [2, 4, 5], .window [1, 3, 10, 14, 14], .window [1, 8, 10, 11, 12], .window [2, 3, 12, 12, 13], .window [2, 4, 10, 13, 13], .window [3, 4, 9, 13, 13], .window [3, 6, 8, 11, 14], .window [3, 7, 7, 11, 14], .window [4, 5, 9, 12, 12], .window [4, 7, 8, 10, 13], .window [5, 5, 7, 12, 13], .window [6, 8, 9, 9, 10], .upper]
  weights := ![(1248 / 1775), (527 / 1775), (629 / 1775), (221 / 1775), (382 / 1775), (764 / 1775), (146 / 1775), (32 / 355), (236 / 1775), (542 / 1775), (469 / 1775), (137 / 1775), (392 / 1775), (89 / 355), (77 / 1775), (255 / 71)]
  low := (101 / 387)
  high := (397 / 1521)

theorem ordinary182_verified : ordinary182.Verified ((33745 / 35997) : ℚ) := by
  decide +kernel

theorem ordinary182_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((101 / 387) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((397 / 1521) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary182_verified hl hr p).trans (by norm_num)

def ordinary183 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 9], .window [0, 5, 6], .window [1, 4, 6], .window [2, 4, 5], .window [1, 3, 10, 14, 14], .window [1, 8, 10, 11, 12], .window [2, 3, 12, 12, 13], .window [2, 4, 10, 13, 13], .window [3, 4, 9, 13, 13], .window [3, 6, 8, 11, 14], .window [3, 7, 7, 11, 14], .window [4, 5, 9, 12, 12], .window [4, 7, 8, 10, 13], .window [5, 5, 7, 12, 13], .window [6, 8, 9, 9, 10], .upper]
  weights := ![(1248 / 1775), (527 / 1775), (629 / 1775), (221 / 1775), (382 / 1775), (764 / 1775), (146 / 1775), (32 / 355), (236 / 1775), (542 / 1775), (469 / 1775), (137 / 1775), (392 / 1775), (89 / 355), (77 / 1775), (255 / 71)]
  low := (397 / 1521)
  high := (175 / 666)

theorem ordinary183_verified : ordinary183.Verified ((14875 / 15762) : ℚ) := by
  decide +kernel

theorem ordinary183_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((397 / 1521) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 666) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary183_verified hl hr p).trans (by norm_num)

def ordinary184 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 4, 7], .window [1, 3, 7], .window [2, 3, 6], .window [2, 4, 5], .window [0, 5, 11, 13, 13], .window [0, 6, 8, 14, 14], .window [0, 10, 10, 10, 12], .window [1, 7, 8, 12, 14], .window [1, 8, 10, 10, 13], .window [1, 9, 9, 11, 12], .window [3, 4, 11, 11, 13], .window [5, 6, 6, 12, 13], .window [5, 6, 8, 11, 12], .window [5, 7, 9, 9, 12], .window [6, 8, 9, 12, 12, 13, 13], .upper]
  weights := ![(39 / 142), (33 / 142), (37 / 71), (34 / 71), (29 / 142), (134 / 355), (51 / 355), (87 / 355), (101 / 355), (169 / 710), (35 / 142), (3 / 710), (23 / 355), (88 / 355), (2 / 71), (255 / 71)]
  low := (175 / 666)
  high := (277 / 1053)

theorem ordinary184_verified : ordinary184.Verified ((23545 / 24921) : ℚ) := by
  decide +kernel

theorem ordinary184_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((175 / 666) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((277 / 1053) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary184_verified hl hr p).trans (by norm_num)

def ordinary185 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 4, 7], .window [1, 3, 7], .window [2, 3, 6], .window [2, 4, 5], .window [0, 5, 11, 13, 13], .window [0, 6, 8, 14, 14], .window [0, 10, 10, 10, 12], .window [1, 7, 8, 12, 14], .window [1, 8, 10, 10, 13], .window [1, 9, 9, 11, 12], .window [3, 4, 11, 11, 13], .window [5, 6, 6, 12, 13], .window [5, 6, 8, 11, 12], .window [5, 7, 9, 9, 12], .window [6, 8, 9, 12, 12, 13, 13], .upper]
  weights := ![(39 / 142), (33 / 142), (37 / 71), (34 / 71), (29 / 142), (134 / 355), (51 / 355), (87 / 355), (101 / 355), (169 / 710), (35 / 142), (3 / 710), (23 / 355), (88 / 355), (2 / 71), (255 / 71)]
  low := (277 / 1053)
  high := (64 / 243)

theorem ordinary185_verified : ordinary185.Verified ((5440 / 5751) : ℚ) := by
  decide +kernel

theorem ordinary185_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((277 / 1053) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 243) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary185_verified hl hr p).trans (by norm_num)

def ordinary186 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 11, 13], .window [0, 3, 9, 14], .window [0, 8, 8, 10], .window [1, 2, 10, 13], .window [1, 6, 7, 12], .window [1, 6, 8, 11], .window [1, 7, 9, 9], .window [2, 3, 7, 14], .window [2, 3, 9, 12], .window [2, 4, 7, 13], .window [4, 4, 7, 11], .window [5, 5, 6, 10], .window [1, 8, 12, 12, 13, 13, 14], .window [1, 10, 12, 12, 12, 13, 13], .window [5, 6, 12, 12, 12, 12, 14], .upper]
  weights := ![(2 / 11), (45 / 77), (18 / 77), (16 / 77), (4 / 77), (32 / 77), (9 / 77), (18 / 77), (2 / 11), (15 / 77), (31 / 77), (36 / 77), (9 / 77), (1 / 11), (5 / 77), (39 / 11)]
  low := (64 / 243)
  high := (23 / 87)

theorem ordinary186_verified : ordinary186.Verified ((299 / 319) : ℚ) := by
  decide +kernel

theorem ordinary186_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((64 / 243) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 87) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary186_verified hl hr p).trans (by norm_num)

def ordinary187 : OrdinaryCertificate 15 15 where
  rows := ![.window [0, 1, 12, 13], .window [0, 6, 10, 10], .window [0, 8, 9, 9], .window [1, 4, 9, 12], .window [1, 6, 8, 11], .window [2, 3, 7, 14], .window [2, 3, 8, 13], .window [4, 4, 4, 14], .window [4, 4, 7, 11], .window [5, 5, 5, 11], .window [0, 9, 11, 12, 12, 13], .window [5, 8, 9, 11, 11, 13], .window [6, 8, 8, 9, 13, 13], .window [8, 8, 9, 9, 10, 13], .upper]
  weights := ![(11 / 40), (29 / 60), (37 / 480), (19 / 48), (79 / 240), (211 / 240), (29 / 240), (29 / 240), (29 / 240), (31 / 96), (79 / 480), (1 / 32), (3 / 16), (1 / 30), (85 / 24)]
  low := (23 / 87)
  high := (143 / 540)

theorem ordinary187_verified : ordinary187.Verified ((2431 / 2592) : ℚ) := by
  decide +kernel

theorem ordinary187_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((23 / 87) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((143 / 540) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary187_verified hl hr p).trans (by norm_num)

def ordinary188 : OrdinaryCertificate 15 15 where
  rows := ![.window [0, 1, 12, 13], .window [0, 6, 10, 10], .window [0, 8, 9, 9], .window [1, 4, 9, 12], .window [1, 6, 8, 11], .window [2, 3, 7, 14], .window [2, 3, 8, 13], .window [4, 4, 4, 14], .window [4, 4, 7, 11], .window [5, 5, 5, 11], .window [0, 9, 11, 12, 12, 13], .window [5, 8, 9, 11, 11, 13], .window [6, 8, 8, 9, 13, 13], .window [8, 8, 9, 9, 10, 13], .upper]
  weights := ![(11 / 40), (29 / 60), (37 / 480), (19 / 48), (79 / 240), (211 / 240), (29 / 240), (29 / 240), (29 / 240), (31 / 96), (79 / 480), (1 / 32), (3 / 16), (1 / 30), (85 / 24)]
  low := (143 / 540)
  high := (31 / 117)

theorem ordinary188_verified : ordinary188.Verified ((2635 / 2808) : ℚ) := by
  decide +kernel

theorem ordinary188_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((143 / 540) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((31 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary188_verified hl hr p).trans (by norm_num)

def ordinary189 : OrdinaryCertificate 15 15 where
  rows := ![.window [0, 1, 12, 13], .window [0, 6, 10, 10], .window [0, 8, 9, 9], .window [1, 4, 9, 12], .window [1, 6, 8, 11], .window [2, 3, 7, 14], .window [2, 3, 8, 13], .window [4, 4, 4, 14], .window [4, 4, 7, 11], .window [5, 5, 5, 11], .window [0, 9, 11, 12, 12, 13], .window [5, 8, 9, 11, 11, 13], .window [6, 8, 8, 9, 13, 13], .window [8, 8, 9, 9, 10, 13], .upper]
  weights := ![(11 / 40), (29 / 60), (37 / 480), (19 / 48), (79 / 240), (211 / 240), (29 / 240), (29 / 240), (29 / 240), (31 / 96), (79 / 480), (1 / 32), (3 / 16), (1 / 30), (85 / 24)]
  low := (31 / 117)
  high := (175 / 657)

theorem ordinary189_verified : ordinary189.Verified ((14875 / 15768) : ℚ) := by
  decide +kernel

theorem ordinary189_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((31 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 657) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary189_verified hl hr p).trans (by norm_num)

def ordinary190 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 11, 14], .window [0, 5, 8, 13], .window [0, 6, 9, 11], .window [1, 5, 10, 10], .window [1, 6, 7, 12], .window [1, 8, 8, 9], .window [2, 3, 7, 14], .window [2, 3, 9, 12], .window [2, 5, 6, 13], .window [2, 5, 7, 12], .window [4, 4, 8, 10], .window [4, 5, 6, 11], .window [3, 8, 10, 11, 13, 13, 14], .window [4, 4, 12, 13, 13, 13, 13], .window [4, 5, 11, 11, 13, 14, 14], .upper]
  weights := ![(63 / 530), (112 / 265), (243 / 530), (50 / 159), (737 / 1590), (82 / 795), (271 / 530), (697 / 1590), (4 / 159), (4 / 159), (17 / 53), (14 / 265), (8 / 159), (58 / 795), (127 / 795), (375 / 106)]
  low := (175 / 657)
  high := (905 / 3393)

theorem ordinary190_verified : ordinary190.Verified ((113125 / 119886) : ℚ) := by
  decide +kernel

theorem ordinary190_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((175 / 657) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((905 / 3393) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary190_verified hl hr p).trans (by norm_num)

def ordinary191 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 12, 13], .window [0, 4, 10, 12], .window [0, 5, 7, 14], .window [0, 7, 8, 11], .window [1, 5, 10, 10], .window [1, 7, 7, 11], .window [2, 2, 8, 14], .window [2, 3, 7, 14], .window [3, 5, 9, 9], .window [3, 6, 6, 11], .window [4, 4, 8, 10], .window [5, 6, 7, 8], .window [2, 7, 11, 12, 13, 13, 14], .window [4, 6, 11, 11, 12, 14, 14], .window [6, 8, 9, 10, 11, 14, 14], .upper]
  weights := ![(625 / 1007), (119 / 1007), (319 / 2014), (207 / 2014), (229 / 1007), (153 / 1007), (695 / 2014), (121 / 1007), (985 / 2014), (787 / 2014), (408 / 1007), (126 / 1007), (191 / 1007), (72 / 1007), (22 / 1007), (375 / 106)]
  low := (905 / 3393)
  high := (101 / 378)

theorem ordinary191_verified : ordinary191.Verified ((12625 / 13356) : ℚ) := by
  decide +kernel

theorem ordinary191_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((905 / 3393) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 378) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary191_verified hl hr p).trans (by norm_num)

def ordinary192 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 1, 10], .window [1, 3, 7], .window [0, 6, 8, 12], .window [2, 3, 8, 13], .window [2, 4, 9, 11], .window [4, 4, 4, 14], .window [4, 4, 8, 10], .window [5, 6, 6, 9], .window [0, 1, 13, 13, 14], .window [0, 3, 12, 12, 14], .window [2, 6, 7, 13, 13], .window [2, 8, 8, 10, 13], .window [3, 6, 6, 12, 14], .window [3, 7, 7, 10, 14], .window [5, 5, 8, 11, 12], .upper]
  weights := ![(191 / 510), (83 / 255), (4 / 51), (1 / 34), (2 / 3), (14 / 255), (43 / 510), (1 / 3), (3 / 10), (21 / 85), (1 / 15), (121 / 510), (8 / 85), (31 / 102), (1 / 3), (60 / 17)]
  low := (101 / 378)
  high := (313 / 1170)

theorem ordinary192_verified : ordinary192.Verified ((626 / 663) : ℚ) := by
  decide +kernel

theorem ordinary192_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((101 / 378) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 1170) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary192_verified hl hr p).trans (by norm_num)

def ordinary193 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 2, 8], .window [0, 1, 11, 14], .window [2, 3, 7, 14], .window [3, 4, 6, 13], .window [3, 4, 9, 10], .window [4, 5, 7, 10], .window [0, 4, 11, 12, 14], .window [0, 5, 11, 12, 13], .window [0, 6, 10, 12, 13], .window [0, 7, 8, 12, 14], .window [0, 8, 11, 11, 11], .window [1, 2, 11, 13, 14], .window [1, 7, 10, 11, 12], .window [3, 5, 11, 11, 11], .window [5, 6, 7, 9, 14], .upper]
  weights := ![(222 / 289), (13 / 289), (43 / 289), (80 / 289), (154 / 289), (31 / 289), (24 / 289), (111 / 289), (74 / 289), (50 / 289), (1 / 17), (24 / 289), (30 / 289), (12 / 289), (135 / 289), (60 / 17)]
  low := (313 / 1170)
  high := (53 / 198)

theorem ordinary193_verified : ordinary193.Verified ((530 / 561) : ℚ) := by
  decide +kernel

theorem ordinary193_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((313 / 1170) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 198) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary193_verified hl hr p).trans (by norm_num)

def ordinary194 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 2, 8], .window [0, 1, 11, 14], .window [2, 3, 7, 14], .window [3, 4, 6, 13], .window [3, 4, 9, 10], .window [4, 5, 7, 10], .window [0, 4, 11, 12, 14], .window [0, 5, 11, 12, 13], .window [0, 6, 10, 12, 13], .window [0, 7, 8, 12, 14], .window [0, 8, 11, 11, 11], .window [1, 2, 11, 13, 14], .window [1, 7, 10, 11, 12], .window [3, 5, 11, 11, 11], .window [5, 6, 7, 9, 14], .upper]
  weights := ![(222 / 289), (13 / 289), (43 / 289), (80 / 289), (154 / 289), (31 / 289), (24 / 289), (111 / 289), (74 / 289), (50 / 289), (1 / 17), (24 / 289), (30 / 289), (12 / 289), (135 / 289), (60 / 17)]
  low := (53 / 198)
  high := (239 / 891)

theorem ordinary194_verified : ordinary194.Verified ((4780 / 5049) : ℚ) := by
  decide +kernel

theorem ordinary194_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((53 / 198) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 891) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary194_verified hl hr p).trans (by norm_num)

def ordinary195 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 2, 8], .window [0, 1, 11, 14], .window [0, 4, 9, 13], .window [0, 5, 9, 12], .window [0, 7, 8, 11], .window [2, 3, 7, 14], .window [2, 4, 6, 14], .window [3, 4, 9, 10], .window [4, 5, 7, 10], .window [0, 6, 10, 12, 13], .window [1, 4, 12, 12, 12], .window [1, 6, 7, 13, 14], .window [2, 5, 9, 11, 14], .window [3, 6, 8, 11, 13], .window [5, 6, 7, 9, 14], .upper]
  weights := ![(8 / 17), (4 / 17), (2 / 17), (9 / 34), (3 / 34), (9 / 34), (1 / 34), (5 / 17), (7 / 17), (5 / 17), (5 / 34), (5 / 34), (4 / 17), (15 / 34), (3 / 34), (60 / 17)]
  low := (239 / 891)
  high := (157 / 585)

theorem ordinary195_verified : ordinary195.Verified ((628 / 663) : ℚ) := by
  decide +kernel

theorem ordinary195_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((239 / 891) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((157 / 585) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary195_verified hl hr p).trans (by norm_num)

def ordinary196 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 3, 8], .window [0, 2, 10, 14], .window [1, 3, 10, 12], .window [1, 4, 7, 14], .window [1, 5, 9, 11], .window [2, 4, 6, 14], .window [2, 6, 8, 10], .window [3, 7, 7, 9], .window [4, 5, 5, 12], .window [0, 3, 12, 13, 13], .window [0, 6, 10, 11, 14], .window [0, 7, 11, 11, 12], .window [2, 3, 8, 14, 14], .window [2, 4, 11, 11, 13], .window [5, 8, 9, 9, 10], .upper]
  weights := ![(25 / 136), (3 / 136), (47 / 408), (185 / 408), (22 / 51), (23 / 68), (29 / 51), (1 / 6), (25 / 136), (199 / 408), (19 / 204), (29 / 136), (19 / 408), (5 / 204), (41 / 204), (60 / 17)]
  low := (157 / 585)
  high := (29 / 108)

theorem ordinary196_verified : ordinary196.Verified ((145 / 153) : ℚ) := by
  decide +kernel

theorem ordinary196_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((157 / 585) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((29 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary196_verified hl hr p).trans (by norm_num)

def ordinary197 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 6, 7, 13], .window [1, 4, 7, 14], .window [1, 6, 8, 11], .window [2, 3, 9, 12], .window [2, 4, 6, 14], .window [2, 5, 9, 10], .window [4, 4, 8, 10], .window [4, 5, 5, 12], .window [0, 3, 11, 13, 14], .window [0, 3, 12, 12, 14], .window [0, 7, 8, 13, 13], .window [1, 4, 10, 13, 13], .window [3, 5, 6, 13, 14], .window [3, 7, 8, 11, 12], .window [5, 6, 7, 9, 14], .upper]
  weights := ![(115 / 306), (7 / 18), (5 / 9), (9 / 34), (1 / 102), (37 / 51), (67 / 306), (11 / 102), (46 / 153), (37 / 153), (25 / 306), (1 / 18), (5 / 102), (22 / 153), (1 / 102), (60 / 17)]
  low := (29 / 108)
  high := (46 / 171)

theorem ordinary197_verified : ordinary197.Verified ((920 / 969) : ℚ) := by
  decide +kernel

theorem ordinary197_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((29 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 171) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary197_verified hl hr p).trans (by norm_num)

def ordinary198 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 0, 11], .window [1, 3, 7], .window [1, 4, 6], .window [0, 4, 10, 12], .window [2, 7, 8, 9], .window [3, 4, 9, 10], .window [5, 5, 8, 8], .window [0, 6, 10, 12, 13], .window [0, 6, 11, 11, 13], .window [2, 5, 8, 12, 14], .window [6, 6, 7, 8, 14], .window [0, 11, 11, 11, 11, 12], .window [2, 5, 9, 13, 13, 14], .window [4, 6, 9, 9, 14, 14], .window [7, 9, 10, 10, 10, 10], .upper]
  weights := ![(9 / 85), (113 / 170), (57 / 170), (9 / 34), (1 / 5), (57 / 170), (1 / 10), (12 / 85), (27 / 85), (9 / 17), (6 / 85), (11 / 170), (23 / 85), (11 / 170), (11 / 170), (60 / 17)]
  low := (46 / 171)
  high := (979 / 3627)

theorem ordinary198_verified : ordinary198.Verified ((19580 / 20553) : ℚ) := by
  decide +kernel

theorem ordinary198_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((46 / 171) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((979 / 3627) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary198_verified hl hr p).trans (by norm_num)

def ordinary199 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 9], .window [0, 1, 12, 13], .window [0, 8, 8, 10], .window [1, 4, 7, 14], .window [1, 6, 9, 10], .window [2, 3, 7, 14], .window [3, 4, 6, 13], .window [4, 5, 5, 12], .window [5, 5, 7, 9], .window [1, 3, 9, 14, 14], .window [1, 8, 10, 11, 11], .window [2, 7, 8, 12, 12], .window [5, 6, 8, 8, 14], .window [0, 10, 11, 11, 11, 13], .window [1, 8, 10, 11, 13, 13], .upper]
  weights := ![(165 / 493), (79 / 493), (104 / 493), (106 / 493), (205 / 493), (200 / 493), (229 / 493), (158 / 493), (59 / 493), (64 / 493), (19 / 493), (128 / 493), (59 / 493), (5 / 17), (20 / 493), (60 / 17)]
  low := (979 / 3627)
  high := (175 / 648)

theorem ordinary199_verified : ordinary199.Verified ((875 / 918) : ℚ) := by
  decide +kernel

theorem ordinary199_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((979 / 3627) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 648) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary199_verified hl hr p).trans (by norm_num)

def ordinary200 : OrdinaryCertificate 16 15 where
  rows := ![.window [1, 2, 8], .window [0, 3, 11, 12], .window [0, 4, 10, 12], .window [0, 7, 9, 10], .window [2, 4, 6, 14], .window [3, 4, 5, 14], .window [5, 5, 6, 10], .window [0, 3, 12, 13, 13], .window [1, 7, 9, 12, 12], .window [2, 3, 11, 11, 14], .window [3, 4, 10, 10, 14], .window [4, 6, 7, 11, 13], .window [7, 7, 8, 8, 11], .window [0, 0, 14, 14, 14, 14], .window [6, 9, 9, 10, 11, 11], .upper]
  weights := ![(185 / 238), (65 / 476), (11 / 238), (71 / 238), (3 / 14), (50 / 119), (69 / 238), (177 / 476), (53 / 238), (1 / 119), (15 / 238), (61 / 238), (53 / 476), (5 / 68), (57 / 238), (60 / 17)]
  low := (175 / 648)
  high := (323 / 1188)

theorem ordinary200_verified : ordinary200.Verified ((95 / 99) : ℚ) := by
  decide +kernel

theorem ordinary200_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((175 / 648) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((323 / 1188) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary200_verified hl hr p).trans (by norm_num)

def ordinary201 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 9], .window [0, 3, 8], .window [1, 2, 8], .window [1, 3, 7], .window [0, 6, 7, 13], .window [3, 4, 6, 13], .window [3, 5, 6, 12], .window [4, 5, 6, 11], .window [0, 5, 10, 12, 14], .window [2, 6, 9, 10, 14], .window [4, 6, 8, 10, 13], .window [4, 7, 8, 10, 12], .window [0, 8, 9, 12, 13, 14], .window [5, 7, 8, 9, 13, 14], .window [2, 9, 10, 11, 12, 13, 14], .upper]
  weights := ![(59 / 204), (11 / 68), (19 / 68), (49 / 68), (7 / 102), (11 / 102), (1 / 102), (125 / 204), (59 / 204), (3 / 68), (8 / 51), (25 / 204), (13 / 68), (3 / 34), (79 / 204), (60 / 17)]
  low := (323 / 1188)
  high := (3 / 11)

theorem ordinary201_verified : ordinary201.Verified ((180 / 187) : ℚ) := by
  decide +kernel

theorem ordinary201_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((323 / 1188) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((3 / 11) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary201_verified hl hr p).trans (by norm_num)

def ordinary202 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 2, 8], .window [0, 3, 7], .window [1, 3, 6], .window [1, 4, 5], .window [2, 2, 6], .window [2, 3, 5], .window [2, 4, 4], .window [2, 4, 13, 13, 13, 13, 13], .window [4, 7, 12, 12, 12, 12, 12], .window [6, 6, 7, 10, 14, 14, 14], .window [6, 6, 7, 13, 13, 13, 13], .window [6, 6, 11, 11, 12, 12, 13], .window [6, 7, 8, 11, 12, 13, 14], .window [8, 10, 10, 10, 11, 11, 11], .window [9, 9, 9, 9, 9, 13, 13], .span 14]
  weights := ![(7081 / 12470), (5389 / 12470), (7081 / 24940), (17859 / 24940), (759 / 24940), (7081 / 24940), (459 / 12470), (1261 / 24940), (996 / 6235), (251 / 1247), (51 / 1247), (441 / 24940), (2069 / 12470), (332 / 1247), (1 / 5), (99 / 430)]
  low := (3 / 11)
  high := (32 / 117)

theorem ordinary202_verified : ordinary202.Verified ((407 / 430) : ℚ) := by
  decide +kernel

theorem ordinary202_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((3 / 11) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((32 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary202_verified hl hr p).trans (by norm_num)

def ordinary203 : OrdinaryCertificate 16 15 where
  rows := ![.window [0, 3, 9, 13], .window [0, 3, 11, 11], .window [0, 5, 9, 11], .window [1, 2, 10, 12], .window [1, 4, 8, 12], .window [1, 4, 9, 11], .window [1, 6, 7, 11], .window [1, 7, 8, 9], .window [2, 3, 7, 13], .window [2, 3, 8, 12], .window [2, 7, 8, 8], .window [4, 5, 6, 10], .window [0, 11, 11, 12, 12, 12, 13], .window [3, 3, 13, 13, 13, 13, 13], .span 14, .lower]
  weights := ![(291 / 545), (23 / 545), (164 / 545), (164 / 545), (127 / 545), (37 / 545), (164 / 545), (53 / 545), (172 / 545), (53 / 545), (156 / 545), (381 / 545), (67 / 545), (3 / 545), 1, (1264 / 109)]
  low := (32 / 117)
  high := (101 / 369)

theorem ordinary203_verified : ordinary203.Verified ((11981 / 12753) : ℚ) := by
  decide +kernel

theorem ordinary203_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((32 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 369) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary203_verified hl hr p).trans (by norm_num)

def ordinary204 : OrdinaryCertificate 12 15 where
  rows := ![.window [1, 4, 5], .window [0, 1, 11, 13], .window [2, 3, 8, 12], .window [2, 3, 9, 11], .window [2, 6, 7, 10], .window [3, 6, 7, 9], .window [0, 4, 11, 12, 13], .window [0, 8, 9, 10, 13], .window [5, 6, 7, 10, 12], .window [8, 8, 8, 8, 8], .span 14, .lower]
  weights := ![(2 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 15), 1, (58 / 5)]
  low := (101 / 369)
  high := (23 / 84)

theorem ordinary204_verified : ordinary204.Verified ((1727 / 1845) : ℚ) := by
  decide +kernel

theorem ordinary204_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((101 / 369) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 84) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary204_verified hl hr p).trans (by norm_num)

def ordinary205 : OrdinaryCertificate 14 15 where
  rows := ![.window [0, 0, 10], .window [1, 3, 6], .window [2, 4, 7, 12], .window [2, 4, 8, 11], .window [5, 5, 7, 8], .window [4, 5, 9, 10, 12], .window [8, 8, 8, 8, 8], .window [0, 5, 11, 13, 13, 13], .window [2, 5, 11, 12, 12, 13], .window [5, 5, 11, 11, 11, 12], .window [7, 8, 10, 10, 10, 10], .window [9, 9, 9, 9, 9, 10], .span 14, .lower]
  weights := ![(16 / 47), 1, (69 / 94), (21 / 94), (15 / 94), (2 / 47), (24 / 235), (15 / 47), (2 / 47), (13 / 94), (5 / 47), (9 / 47), 1, (58 / 5)]
  low := (23 / 84)
  high := (175 / 639)

theorem ordinary205_verified : ordinary205.Verified ((589 / 630) : ℚ) := by
  decide +kernel

theorem ordinary205_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((23 / 84) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 639) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary205_verified hl hr p).trans (by norm_num)

def ordinary206 : OrdinaryCertificate 15 15 where
  rows := ![.window [0, 3, 7], .window [1, 2, 7], .window [0, 2, 11, 12], .window [0, 5, 9, 11], .window [1, 3, 9, 12], .window [1, 5, 8, 11], .window [2, 3, 7, 13], .window [4, 5, 6, 10], .window [0, 4, 11, 12, 13], .window [2, 6, 9, 11, 12], .window [8, 8, 8, 8, 8], .window [3, 10, 10, 10, 11, 11], .window [0, 9, 9, 13, 13, 13, 13], .span 14, .lower]
  weights := ![(5 / 13), (6 / 13), (2 / 13), (1 / 13), (5 / 13), (2 / 13), (2 / 13), (10 / 13), (3 / 13), (3 / 13), (11 / 65), (1 / 13), (2 / 13), 1, (58 / 5)]
  low := (175 / 639)
  high := (461 / 1683)

theorem ordinary206_verified : ordinary206.Verified ((199 / 213) : ℚ) := by
  decide +kernel

theorem ordinary206_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((175 / 639) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 1683) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary206_verified hl hr p).trans (by norm_num)

def ordinary207 : OrdinaryCertificate 15 15 where
  rows := ![.window [0, 3, 7], .window [1, 2, 7], .window [0, 2, 11, 12], .window [0, 5, 9, 11], .window [1, 3, 9, 12], .window [1, 5, 8, 11], .window [2, 3, 7, 13], .window [4, 5, 6, 10], .window [0, 4, 11, 12, 13], .window [2, 6, 9, 11, 12], .window [8, 8, 8, 8, 8], .window [3, 10, 10, 10, 11, 11], .window [0, 9, 9, 13, 13, 13, 13], .span 14, .lower]
  weights := ![(5 / 13), (6 / 13), (2 / 13), (1 / 13), (5 / 13), (2 / 13), (2 / 13), (10 / 13), (3 / 13), (3 / 13), (11 / 65), (1 / 13), (2 / 13), 1, (58 / 5)]
  low := (461 / 1683)
  high := (37 / 135)

theorem ordinary207_verified : ordinary207.Verified ((873 / 935) : ℚ) := by
  decide +kernel

theorem ordinary207_upper {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((461 / 1683) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 135) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary207_verified hl hr p).trans (by norm_num)

def ordinaryLayer15Grid : OrdinaryGrid 32 15 where
  boundary := ![(37 / 144), (757 / 2925), (7 / 27), (46 / 177), (43 / 165), (535 / 2052), (101 / 387), (397 / 1521), (175 / 666), (277 / 1053), (64 / 243), (23 / 87), (143 / 540), (31 / 117), (175 / 657), (905 / 3393), (101 / 378), (313 / 1170), (53 / 198), (239 / 891), (157 / 585), (29 / 108), (46 / 171), (979 / 3627), (175 / 648), (323 / 1188), (3 / 11), (32 / 117), (101 / 369), (23 / 84), (175 / 639), (461 / 1683), (37 / 135)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary176_upper hl hr p
    · exact ordinary177_upper hl hr p
    · exact ordinary178_upper hl hr p
    · exact ordinary179_upper hl hr p
    · exact ordinary180_upper hl hr p
    · exact ordinary181_upper hl hr p
    · exact ordinary182_upper hl hr p
    · exact ordinary183_upper hl hr p
    · exact ordinary184_upper hl hr p
    · exact ordinary185_upper hl hr p
    · exact ordinary186_upper hl hr p
    · exact ordinary187_upper hl hr p
    · exact ordinary188_upper hl hr p
    · exact ordinary189_upper hl hr p
    · exact ordinary190_upper hl hr p
    · exact ordinary191_upper hl hr p
    · exact ordinary192_upper hl hr p
    · exact ordinary193_upper hl hr p
    · exact ordinary194_upper hl hr p
    · exact ordinary195_upper hl hr p
    · exact ordinary196_upper hl hr p
    · exact ordinary197_upper hl hr p
    · exact ordinary198_upper hl hr p
    · exact ordinary199_upper hl hr p
    · exact ordinary200_upper hl hr p
    · exact ordinary201_upper hl hr p
    · exact ordinary202_upper hl hr p
    · exact ordinary203_upper hl hr p
    · exact ordinary204_upper hl hr p
    · exact ordinary205_upper hl hr p
    · exact ordinary206_upper hl hr p
    · exact ordinary207_upper hl hr p


theorem ordinaryLayer15_bound {β : ℝ} {x : Fin 15 → ℝ}
    (hl : (((37 / 144) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 135) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer15Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
