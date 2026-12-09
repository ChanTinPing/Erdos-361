import JSP000299.Certificates.OrdinaryChoiceGrid

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary000 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 4], .window [0, 2, 2], .window [1, 1, 2], .window [0, 3, 3, 4], .window [4, 4, 4, 4, 4, 4, 4], .upper]
  weights := ![(1 / 8), (1 / 4), (1 / 2), (1 / 2), (3 / 56), (10 / 7)]
  low := (37 / 54)
  high := (25 / 36)

theorem ordinary000_verified : ordinary000.Verified ((125 / 126) : ℚ) := by
  decide +kernel

theorem ordinary000_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((37 / 54) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((25 / 36) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary000_verified hl hr p).trans (by norm_num)

def ordinary001 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 1, 2], .window [2, 2, 3, 3], .window [3, 4, 4, 4, 4, 4, 4], .upper]
  weights := ![(2 / 3), (1 / 3), (1 / 6), (1 / 12), (1 / 6), (17 / 12)]
  low := (25 / 36)
  high := (23 / 33)

theorem ordinary001_verified : ordinary001.Verified ((391 / 396) : ℚ) := by
  decide +kernel

theorem ordinary001_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((25 / 36) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 33) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary001_verified hl hr p).trans (by norm_num)

def ordinary002 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 1, 2], .window [2, 3, 4, 4, 4, 4], .window [3, 3, 3, 4, 4, 4], .upper]
  weights := ![(9 / 13), (4 / 13), (2 / 13), (3 / 13), (1 / 39), (55 / 39)]
  low := (23 / 33)
  high := (101 / 144)

theorem ordinary002_verified : ordinary002.Verified ((5555 / 5616) : ℚ) := by
  decide +kernel

theorem ordinary002_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((23 / 33) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 144) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary002_verified hl hr p).trans (by norm_num)

def ordinary003 : OrdinaryCertificate 5 5 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 2, 4, 4, 4], .window [2, 2, 3, 4, 4], .upper]
  weights := ![(4 / 5), (1 / 5), (1 / 5), (1 / 5), (7 / 5)]
  low := (101 / 144)
  high := (32 / 45)

theorem ordinary003_verified : ordinary003.Verified ((224 / 225) : ℚ) := by
  decide +kernel

theorem ordinary003_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((101 / 144) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((32 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary003_verified hl hr p).trans (by norm_num)

def ordinary004 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 4], .window [0, 1, 3], .window [0, 1, 4, 4], .window [0, 3, 3, 3], .window [1, 2, 2, 4], .upper]
  weights := ![(3 / 22), (7 / 22), (2 / 11), (5 / 22), (1 / 2), (15 / 11)]
  low := (32 / 45)
  high := (175 / 243)

theorem ordinary004_verified : ordinary004.Verified ((875 / 891) : ℚ) := by
  decide +kernel

theorem ordinary004_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((32 / 45) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 243) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary004_verified hl hr p).trans (by norm_num)

def ordinary005 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 4], .window [0, 1, 3], .window [0, 1, 4, 4], .window [0, 3, 3, 3], .window [1, 2, 2, 4], .upper]
  weights := ![(3 / 22), (7 / 22), (2 / 11), (5 / 22), (1 / 2), (15 / 11)]
  low := (175 / 243)
  high := (13 / 18)

theorem ordinary005_verified : ordinary005.Verified ((65 / 66) : ℚ) := by
  decide +kernel

theorem ordinary005_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((175 / 243) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((13 / 18) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary005_verified hl hr p).trans (by norm_num)

def ordinary006 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 4], .window [0, 1, 3], .window [0, 1, 4, 4], .window [0, 3, 3, 3], .window [1, 2, 2, 4], .upper]
  weights := ![(3 / 22), (7 / 22), (2 / 11), (5 / 22), (1 / 2), (15 / 11)]
  low := (13 / 18)
  high := (46 / 63)

theorem ordinary006_verified : ordinary006.Verified ((230 / 231) : ℚ) := by
  decide +kernel

theorem ordinary006_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((13 / 18) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary006_verified hl hr p).trans (by norm_num)

def ordinary007 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 1, 2], .window [1, 1, 1], .window [0, 2, 4, 4, 4], .window [0, 3, 3, 4, 4], .window [2, 2, 3, 3, 4], .upper]
  weights := ![(11 / 18), (7 / 54), (1 / 18), (1 / 3), (1 / 6), (35 / 27)]
  low := (3 / 4)
  high := (23 / 30)

theorem ordinary007_verified : ordinary007.Verified ((161 / 162) : ℚ) := by
  decide +kernel

theorem ordinary007_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((3 / 4) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 30) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary007_verified hl hr p).trans (by norm_num)

def ordinary008 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 3], .window [0, 1, 2], .window [1, 1, 1], .window [0, 3, 4, 4, 4, 4], .window [2, 3, 3, 3, 4, 4], .upper]
  weights := ![(1 / 13), (19 / 26), (7 / 78), (3 / 26), (7 / 26), (50 / 39)]
  low := (23 / 30)
  high := (7 / 9)

theorem ordinary008_verified : ordinary008.Verified ((350 / 351) : ℚ) := by
  decide +kernel

theorem ordinary008_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((23 / 30) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((7 / 9) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary008_verified hl hr p).trans (by norm_num)

def ordinary009 : OrdinaryCertificate 6 5 where
  rows := ![.window [1, 1, 1], .window [0, 0, 4, 4], .window [0, 2, 3, 3], .window [1, 1, 2, 4], .window [2, 2, 2, 2], .endpointHigh 4 11]
  weights := ![(10 / 49), (1 / 4), (1 / 2), (19 / 98), (15 / 196), (15 / 49)]
  low := (64 / 81)
  high := (101 / 126)

theorem ordinary009_verified : ordinary009.Verified ((1615 / 1617) : ℚ) := by
  decide +kernel

theorem ordinary009_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((64 / 81) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 126) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary009_verified hl hr p).trans (by norm_num)

def ordinary010 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 3], .window [1, 1, 1], .window [2, 2, 2, 2], .window [1, 3, 3, 3, 3], .endpointHigh 4 11, .lower]
  weights := ![(1 / 2), (7 / 24), (1 / 4), (1 / 8), 1, (17 / 6)]
  low := (101 / 126)
  high := (239 / 297)

theorem ordinary010_verified : ordinary010.Verified ((8245 / 8316) : ℚ) := by
  decide +kernel

theorem ordinary010_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((101 / 126) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 297) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary010_verified hl hr p).trans (by norm_num)

def ordinary011 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 3], .window [1, 1, 1], .window [2, 2, 2, 2], .window [1, 3, 3, 3, 3], .endpointLow 4 11, .upper]
  weights := ![(1 / 2), (7 / 24), (1 / 4), (1 / 8), 1, (1 / 6)]
  low := (239 / 297)
  high := (46 / 57)

theorem ordinary011_verified : ordinary011.Verified ((1849 / 1881) : ℚ) := by
  decide +kernel

theorem ordinary011_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((239 / 297) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 57) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary011_verified hl hr p).trans (by norm_num)

def ordinary012 : OrdinaryCertificate 6 5 where
  rows := ![.window [0, 0, 3], .window [0, 1, 2], .window [1, 1, 3, 3], .window [1, 2, 2, 3], .endpointLow 4 11, .upper]
  weights := ![(1 / 3), (1 / 3), (1 / 6), (1 / 3), 1, (1 / 6)]
  low := (46 / 57)
  high := (175 / 216)

theorem ordinary012_verified : ordinary012.Verified ((14021 / 14256) : ℚ) := by
  decide +kernel

theorem ordinary012_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((46 / 57) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 216) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary012_verified hl hr p).trans (by norm_num)

def ordinary013 : OrdinaryCertificate 5 5 where
  rows := ![.window [0, 0, 3], .window [1, 1, 1], .window [1, 2, 2, 3], .span 4, .endpointLow 4 11]
  weights := ![(1 / 2), (1 / 6), (1 / 2), (1 / 24), (23 / 24)]
  low := (175 / 216)
  high := (37 / 45)

theorem ordinary013_verified : ordinary013.Verified ((2339 / 2376) : ℚ) := by
  decide +kernel

theorem ordinary013_upper {β : ℝ} {x : Fin 5 → ℝ}
    (hl : (((175 / 216) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((37 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary013_verified hl hr p).trans (by norm_num)


def exceptional5 (β : ℝ) : Prop := (((46 / 63) : ℚ) : ℝ) ≤ β ∧ β ≤ (((3 / 4) : ℚ) : ℝ) ∨ (((7 / 9) : ℚ) : ℝ) ≤ β ∧ β ≤ (((64 / 81) : ℚ) : ℝ)
def layer5Grid : OrdinaryChoiceGrid 16 5 exceptional5 where
  boundary := ![(37 / 54), (25 / 36), (23 / 33), (101 / 144), (32 / 45), (175 / 243), (13 / 18), (46 / 63), (3 / 4), (23 / 30), (7 / 9), (64 / 81), (101 / 126), (239 / 297), (46 / 57), (175 / 216), (37 / 45)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact Or.inl (ordinary000_upper hl hr p)
    · exact Or.inl (ordinary001_upper hl hr p)
    · exact Or.inl (ordinary002_upper hl hr p)
    · exact Or.inl (ordinary003_upper hl hr p)
    · exact Or.inl (ordinary004_upper hl hr p)
    · exact Or.inl (ordinary005_upper hl hr p)
    · exact Or.inl (ordinary006_upper hl hr p)
    · exact Or.inr (Or.inl ⟨hl,hr⟩)
    · exact Or.inl (ordinary007_upper hl hr p)
    · exact Or.inl (ordinary008_upper hl hr p)
    · exact Or.inr (Or.inr ⟨hl,hr⟩)
    · exact Or.inl (ordinary009_upper hl hr p)
    · exact Or.inl (ordinary010_upper hl hr p)
    · exact Or.inl (ordinary011_upper hl hr p)
    · exact Or.inl (ordinary012_upper hl hr p)
    · exact Or.inl (ordinary013_upper hl hr p)

theorem layer5_ordinary_upper {β : ℝ} {x : Fin 5→ℝ}
    (hl : (((37 / 54) : ℚ) : ℝ)≤β) (hr : β≤(((37 / 45) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i,x i)≤1 ∨ exceptional5 β :=
  layer5Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates.FiveSeven
