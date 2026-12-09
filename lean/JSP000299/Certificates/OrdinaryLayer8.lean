import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators
namespace JSP000299.Certificates
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary000 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 1, 5], .window [2, 2, 2], .window [1, 3, 4, 7], .window [2, 3, 3, 7], .window [3, 3, 5, 6, 7], .window [3, 4, 4, 6, 7], .window [0, 7, 7, 7, 7, 7, 7], .window [6, 6, 6, 6, 6, 6, 6], .upper]
  weights := ![(24 / 25), (4 / 15), (1 / 25), (1 / 5), (1 / 25), (12 / 25), (1 / 25), (12 / 175), (44 / 21)]
  low := (37 / 81)
  high := (25 / 54)

theorem ordinary000_verified : ordinary000.Verified ((550 / 567) : ℚ) := by
  decide +kernel

theorem ordinary000_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((37 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 54) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary000_verified hl hr p).trans (by norm_num)

def ordinary001 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [0, 3, 3], .window [1, 1, 4], .window [1, 2, 3], .window [3, 4, 6, 7, 7, 7, 7], .window [4, 6, 6, 6, 6, 6, 7], .window [5, 5, 5, 6, 6, 7, 7], .upper]
  weights := ![(2 / 15), (82 / 135), (7 / 27), (32 / 135), (53 / 135), (4 / 45), (1 / 15), (13 / 45), (56 / 27)]
  low := (25 / 54)
  high := (46 / 99)

theorem ordinary001_verified : ordinary001.Verified ((2576 / 2673) : ℚ) := by
  decide +kernel

theorem ordinary001_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((25 / 54) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary001_verified hl hr p).trans (by norm_num)

def ordinary002 : OrdinaryCertificate 8 8 where
  rows := ![.window [0, 1, 5], .window [0, 2, 4], .window [1, 2, 3], .window [2, 2, 2], .window [3, 3, 5, 7, 7, 7], .window [3, 4, 6, 6, 6, 7], .window [4, 4, 5, 6, 6, 7], .upper]
  weights := ![(3 / 5), (2 / 5), (2 / 5), (1 / 15), (1 / 5), (1 / 5), (1 / 5), (31 / 15)]
  low := (46 / 99)
  high := (101 / 216)

theorem ordinary002_verified : ordinary002.Verified ((3131 / 3240) : ℚ) := by
  decide +kernel

theorem ordinary002_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((46 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 216) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary002_verified hl hr p).trans (by norm_num)

def ordinary003 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 6], .window [0, 2, 4], .window [1, 2, 3], .window [0, 2, 7, 7, 7], .window [0, 3, 6, 7, 7], .window [1, 4, 5, 6, 7], .window [2, 3, 6, 6, 6], .window [3, 3, 5, 5, 7], .upper]
  weights := ![(3 / 13), (35 / 78), (35 / 78), (7 / 156), (7 / 156), (43 / 78), (3 / 52), (35 / 156), (80 / 39)]
  low := (101 / 216)
  high := (64 / 135)

theorem ordinary003_verified : ordinary003.Verified ((1024 / 1053) : ℚ) := by
  decide +kernel

theorem ordinary003_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((101 / 216) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 135) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary003_verified hl hr p).trans (by norm_num)

def ordinary004 : OrdinaryCertificate 5 8 where
  rows := ![.window [0, 1, 6, 7], .window [0, 3, 4, 7], .window [1, 3, 5, 5], .window [2, 2, 4, 6], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), 2]
  low := (64 / 135)
  high := (175 / 369)

theorem ordinary004_verified : ordinary004.Verified ((350 / 369) : ℚ) := by
  decide +kernel

theorem ordinary004_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((64 / 135) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 369) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary004_verified hl hr p).trans (by norm_num)

def ordinary005 : OrdinaryCertificate 6 8 where
  rows := ![.window [0, 2, 6, 6], .window [0, 3, 4, 7], .window [1, 1, 5, 7], .window [1, 3, 5, 5], .window [2, 2, 4, 6], .upper]
  weights := ![(1 / 3), (2 / 3), (1 / 3), (1 / 3), (1 / 3), 2]
  low := (175 / 369)
  high := (43 / 90)

theorem ordinary005_verified : ordinary005.Verified ((43 / 45) : ℚ) := by
  decide +kernel

theorem ordinary005_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((175 / 369) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((43 / 90) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary005_verified hl hr p).trans (by norm_num)

def ordinary006 : OrdinaryCertificate 6 8 where
  rows := ![.window [0, 2, 6, 6], .window [0, 3, 4, 7], .window [1, 1, 5, 7], .window [1, 3, 5, 5], .window [2, 2, 4, 6], .upper]
  weights := ![(1 / 3), (2 / 3), (1 / 3), (1 / 3), (1 / 3), 2]
  low := (43 / 90)
  high := (23 / 48)

theorem ordinary006_verified : ordinary006.Verified ((23 / 24) : ℚ) := by
  decide +kernel

theorem ordinary006_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((43 / 90) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 48) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary006_verified hl hr p).trans (by norm_num)

def ordinary007 : OrdinaryCertificate 5 8 where
  rows := ![.window [0, 1, 6, 7], .window [0, 2, 5, 7], .window [1, 4, 4, 5], .window [2, 3, 3, 6], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), 2]
  low := (23 / 48)
  high := (13 / 27)

theorem ordinary007_verified : ordinary007.Verified ((26 / 27) : ℚ) := by
  decide +kernel

theorem ordinary007_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((23 / 48) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((13 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary007_verified hl hr p).trans (by norm_num)

def ordinary008 : OrdinaryCertificate 5 8 where
  rows := ![.window [0, 1, 6, 7], .window [0, 2, 5, 7], .window [1, 4, 4, 5], .window [2, 3, 3, 6], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), 2]
  low := (13 / 27)
  high := (239 / 495)

theorem ordinary008_verified : ordinary008.Verified ((478 / 495) : ℚ) := by
  decide +kernel

theorem ordinary008_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((13 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 495) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary008_verified hl hr p).trans (by norm_num)

def ordinary009 : OrdinaryCertificate 5 8 where
  rows := ![.window [0, 1, 6, 7], .window [0, 2, 5, 7], .window [1, 4, 4, 5], .window [2, 3, 3, 6], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 2), 2]
  low := (239 / 495)
  high := (35 / 72)

theorem ordinary009_verified : ordinary009.Verified ((35 / 36) : ℚ) := by
  decide +kernel

theorem ordinary009_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((239 / 495) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary009_verified hl hr p).trans (by norm_num)

def ordinary010 : OrdinaryCertificate 7 8 where
  rows := ![.window [0, 1, 6, 7], .window [0, 4, 4, 6], .window [0, 4, 5, 5], .window [1, 2, 5, 6], .window [1, 3, 3, 7], .window [2, 2, 3, 7], .upper]
  weights := ![(1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), (1 / 3), 2]
  low := (35 / 72)
  high := (101 / 207)

theorem ordinary010_verified : ordinary010.Verified ((202 / 207) : ℚ) := by
  decide +kernel

theorem ordinary010_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((35 / 72) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 207) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary010_verified hl hr p).trans (by norm_num)

def ordinary011 : OrdinaryCertificate 8 8 where
  rows := ![.window [0, 2, 4], .window [1, 1, 4], .window [1, 2, 3], .window [0, 0, 7, 7], .window [1, 2, 6, 6, 7], .window [3, 3, 4, 6, 6], .window [3, 4, 5, 5, 5], .upper]
  weights := ![(1 / 3), (1 / 6), (1 / 3), (1 / 3), (1 / 3), (1 / 6), (1 / 3), 2]
  low := (101 / 207)
  high := (53 / 108)

theorem ordinary011_verified : ordinary011.Verified ((53 / 54) : ℚ) := by
  decide +kernel

theorem ordinary011_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((101 / 207) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((53 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary011_verified hl hr p).trans (by norm_num)

def ordinary012 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 6], .window [0, 2, 4], .window [1, 3, 3, 7], .window [1, 4, 4, 5], .window [0, 3, 5, 7, 7], .window [1, 2, 6, 6, 7], .window [2, 3, 4, 6, 7], .window [2, 5, 5, 5, 5], .upper]
  weights := ![(1 / 4), (5 / 12), (5 / 12), (1 / 4), (1 / 12), (1 / 3), (1 / 12), (1 / 6), 2]
  low := (53 / 108)
  high := (46 / 93)

theorem ordinary012_verified : ordinary012.Verified ((92 / 93) : ℚ) := by
  decide +kernel

theorem ordinary012_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((53 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 93) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary012_verified hl hr p).trans (by norm_num)

def ordinary013 : OrdinaryCertificate 6 8 where
  rows := ![.window [0, 0, 6], .window [1, 1, 6, 6], .window [2, 2, 5, 5], .window [3, 3, 4, 4], .window [1, 2, 5, 7, 7], .upper]
  weights := ![(1 / 2), (1 / 4), (1 / 4), (1 / 2), (1 / 2), 2]
  low := (46 / 93)
  high := (175 / 351)

theorem ordinary013_verified : ordinary013.Verified ((350 / 351) : ℚ) := by
  decide +kernel

theorem ordinary013_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((46 / 93) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 351) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary013_verified hl hr p).trans (by norm_num)

def ordinary014 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 6], .window [1, 2, 3], .window [0, 4, 5, 5], .window [2, 2, 4, 6], .window [1, 3, 6, 6, 6], .window [3, 3, 5, 5, 6], .window [3, 4, 4, 4, 7], .window [1, 5, 5, 6, 7, 7, 7], .upper]
  weights := ![(15 / 38), (13 / 19), (4 / 19), (3 / 19), (1 / 19), (1 / 38), (4 / 19), (5 / 19), 2]
  low := (175 / 351)
  high := (1 / 2)

theorem ordinary014_verified : ordinary014.Verified (1 : ℚ) := by
  decide +kernel

theorem ordinary014_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((175 / 351) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((1 / 2) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary014_verified hl hr p).trans (by norm_num)

def ordinary015 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 5], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [3, 3, 6, 6, 6, 7, 7], .window [4, 4, 4, 6, 6, 7, 7], .window [4, 4, 5, 5, 6, 7, 7], .window [4, 4, 6, 6, 6, 6, 6], .upper]
  weights := ![(21 / 79), (37 / 79), (29 / 79), (21 / 79), (13 / 158), (4 / 79), (29 / 79), (9 / 158), (152 / 79)]
  low := (1 / 2)
  high := (461 / 918)

theorem ordinary015_verified : ordinary015.Verified ((35036 / 36261) : ℚ) := by
  decide +kernel

theorem ordinary015_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((1 / 2) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((461 / 918) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary015_verified hl hr p).trans (by norm_num)

def ordinary016 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 5], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [3, 3, 6, 6, 6, 7, 7], .window [4, 4, 4, 6, 6, 7, 7], .window [4, 4, 5, 5, 6, 7, 7], .window [4, 4, 6, 6, 6, 6, 6], .upper]
  weights := ![(21 / 79), (37 / 79), (29 / 79), (21 / 79), (13 / 158), (4 / 79), (29 / 79), (9 / 158), (152 / 79)]
  low := (461 / 918)
  high := (32 / 63)

theorem ordinary016_verified : ordinary016.Verified ((4864 / 4977) : ℚ) := by
  decide +kernel

theorem ordinary016_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((461 / 918) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((32 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary016_verified hl hr p).trans (by norm_num)

def ordinary017 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 6, 7], .window [0, 1, 5, 7], .window [0, 1, 6, 6], .window [1, 2, 3, 7], .window [2, 2, 4, 5], .window [2, 3, 3, 5], .window [2, 3, 4, 4], .window [1, 5, 5, 6, 7, 7, 7], .endpointHigh 7 18]
  weights := ![(59 / 1293), (200 / 431), (575 / 1293), (34 / 1293), (175 / 1293), (350 / 1293), (559 / 1293), (28 / 431), (116 / 431)]
  low := (32 / 63)
  high := (55 / 108)

theorem ordinary017_verified : ordinary017.Verified ((11252 / 11637) : ℚ) := by
  decide +kernel

theorem ordinary017_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((32 / 63) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((55 / 108) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary017_verified hl hr p).trans (by norm_num)

def ordinary018 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 6, 7], .window [0, 1, 6, 6], .window [0, 3, 5, 5], .window [0, 4, 4, 5], .window [1, 2, 3, 7], .window [1, 2, 5, 5], .window [2, 3, 4, 4], .endpointHigh 7 18, .lower]
  weights := ![(2 / 15), (13 / 30), (7 / 30), (1 / 15), (1 / 3), (7 / 30), (13 / 30), (8 / 15), (28 / 15)]
  low := (55 / 108)
  high := (101 / 198)

theorem ordinary018_verified : ordinary018.Verified ((391 / 405) : ℚ) := by
  decide +kernel

theorem ordinary018_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((55 / 108) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 198) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary018_verified hl hr p).trans (by norm_num)

def ordinary019 : OrdinaryCertificate 8 8 where
  rows := ![.window [0, 1, 4], .window [1, 1, 5, 6], .window [1, 2, 5, 5], .window [2, 2, 3, 6], .window [2, 3, 3, 5], .window [0, 4, 5, 6, 6], .endpointHigh 7 18, .lower]
  weights := ![(13 / 19), (2 / 19), (2 / 19), (5 / 19), (7 / 19), (6 / 19), 1, (98 / 19)]
  low := (101 / 198)
  high := (23 / 45)

theorem ordinary019_verified : ordinary019.Verified ((5426 / 5643) : ℚ) := by
  decide +kernel

theorem ordinary019_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((101 / 198) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary019_verified hl hr p).trans (by norm_num)

def ordinary020 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 5], .window [1, 1, 3], .window [1, 2, 2], .window [2, 3, 4, 4], .window [0, 3, 6, 6, 6], .window [1, 4, 5, 5, 6], .window [3, 3, 5, 5, 5], .endpointHigh 7 18, .lower]
  weights := ![(155 / 418), (49 / 209), (64 / 209), (81 / 209), (54 / 209), (47 / 209), (25 / 418), 1, (98 / 19)]
  low := (23 / 45)
  high := (175 / 342)

theorem ordinary020_verified : ordinary020.Verified ((2453 / 2565) : ℚ) := by
  decide +kernel

theorem ordinary020_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((23 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 342) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary020_verified hl hr p).trans (by norm_num)

def ordinary021 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 5], .window [0, 1, 4], .window [1, 2, 2], .window [1, 2, 5, 5], .window [3, 3, 3, 4], .window [2, 4, 4, 5, 6], .window [3, 3, 5, 6, 6, 6], .endpointHigh 7 18, .lower]
  weights := ![(14 / 57), (29 / 57), (77 / 228), (35 / 228), (17 / 114), (13 / 76), (21 / 76), 1, (98 / 19)]
  low := (175 / 342)
  high := (83 / 162)

theorem ordinary021_verified : ordinary021.Verified ((9292 / 9747) : ℚ) := by
  decide +kernel

theorem ordinary021_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((175 / 342) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((83 / 162) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary021_verified hl hr p).trans (by norm_num)

def ordinary022 : OrdinaryCertificate 9 8 where
  rows := ![.window [0, 0, 5], .window [0, 1, 4], .window [1, 2, 5, 5], .window [2, 2, 3, 6], .window [2, 3, 4, 4], .window [3, 3, 3, 6, 6], .window [2, 3, 6, 6, 6, 6], .span 7, .endpointLow 7 18]
  weights := ![(1 / 5), (3 / 5), (2 / 5), (13 / 95), (1 / 5), (17 / 95), (12 / 95), (16 / 133), (117 / 133)]
  low := (83 / 162)
  high := (37 / 72)

theorem ordinary022_verified : ordinary022.Verified ((1138 / 1197) : ℚ) := by
  decide +kernel

theorem ordinary022_upper {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((83 / 162) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary022_verified hl hr p).trans (by norm_num)

def ordinaryLayer8Grid : OrdinaryGrid 23 8 where
  boundary := ![(37 / 81), (25 / 54), (46 / 99), (101 / 216), (64 / 135), (175 / 369), (43 / 90), (23 / 48), (13 / 27), (239 / 495), (35 / 72), (101 / 207), (53 / 108), (46 / 93), (175 / 351), (1 / 2), (461 / 918), (32 / 63), (55 / 108), (101 / 198), (23 / 45), (175 / 342), (83 / 162), (37 / 72)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact ordinary000_upper hl hr p
    · exact ordinary001_upper hl hr p
    · exact ordinary002_upper hl hr p
    · exact ordinary003_upper hl hr p
    · exact ordinary004_upper hl hr p
    · exact ordinary005_upper hl hr p
    · exact ordinary006_upper hl hr p
    · exact ordinary007_upper hl hr p
    · exact ordinary008_upper hl hr p
    · exact ordinary009_upper hl hr p
    · exact ordinary010_upper hl hr p
    · exact ordinary011_upper hl hr p
    · exact ordinary012_upper hl hr p
    · exact ordinary013_upper hl hr p
    · exact ordinary014_upper hl hr p
    · exact ordinary015_upper hl hr p
    · exact ordinary016_upper hl hr p
    · exact ordinary017_upper hl hr p
    · exact ordinary018_upper hl hr p
    · exact ordinary019_upper hl hr p
    · exact ordinary020_upper hl hr p
    · exact ordinary021_upper hl hr p
    · exact ordinary022_upper hl hr p


theorem ordinaryLayer8_bound {β : ℝ} {x : Fin 8 → ℝ}
    (hl : (((37 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 72) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  ordinaryLayer8Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates
