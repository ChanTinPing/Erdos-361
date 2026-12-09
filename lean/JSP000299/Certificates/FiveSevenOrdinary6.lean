import JSP000299.Certificates.OrdinaryChoiceGrid

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary014 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 0, 5], .window [0, 1, 4], .window [2, 2, 3, 5], .window [3, 3, 3, 3], .window [1, 5, 5, 5, 5, 5], .window [2, 4, 5, 5, 5, 5], .upper]
  weights := ![(1 / 36), (17 / 18), (17 / 36), (19 / 144), (1 / 18), (1 / 18), (27 / 16)]
  low := (37 / 63)
  high := (175 / 297)

theorem ordinary014_verified : ordinary014.Verified ((175 / 176) : ℚ) := by
  decide +kernel

theorem ordinary014_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((37 / 63) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 297) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary014_verified hl hr p).trans (by norm_num)

def ordinary015 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [2, 5, 5, 5, 5, 5, 5], .window [4, 4, 4, 5, 5, 5, 5], .upper]
  weights := ![(35 / 122), (87 / 122), (35 / 122), (17 / 122), (1 / 122), (29 / 122), (102 / 61)]
  low := (175 / 297)
  high := (23 / 39)

theorem ordinary015_verified : ordinary015.Verified ((782 / 793) : ℚ) := by
  decide +kernel

theorem ordinary015_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((175 / 297) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 39) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary015_verified hl hr p).trans (by norm_num)

def ordinary016 : OrdinaryCertificate 5 6 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 2, 2], .window [3, 3, 4, 5, 5, 5], .upper]
  weights := ![(2 / 3), (1 / 3), (1 / 3), (1 / 3), (5 / 3)]
  low := (23 / 39)
  high := (101 / 171)

theorem ordinary016_verified : ordinary016.Verified ((505 / 513) : ℚ) := by
  decide +kernel

theorem ordinary016_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((23 / 39) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 171) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary016_verified hl hr p).trans (by norm_num)

def ordinary017 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 2, 2], .window [1, 3, 4, 5, 5], .window [2, 2, 4, 5, 5], .window [2, 3, 4, 4, 5], .upper]
  weights := ![(13 / 29), (16 / 29), (4 / 29), (12 / 29), (2 / 29), (1 / 29), (48 / 29)]
  low := (101 / 171)
  high := (16 / 27)

theorem ordinary017_verified : ordinary017.Verified ((256 / 261) : ℚ) := by
  decide +kernel

theorem ordinary017_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((101 / 171) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((16 / 27) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary017_verified hl hr p).trans (by norm_num)

def ordinary018 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 4], .window [0, 2, 4, 5], .window [0, 3, 3, 5], .window [1, 1, 4, 5], .window [1, 2, 3, 5], .window [2, 2, 3, 4], .upper]
  weights := ![(6 / 13), (4 / 13), (3 / 13), (1 / 13), (5 / 13), (2 / 13), (21 / 13)]
  low := (16 / 27)
  high := (3 / 5)

theorem ordinary018_verified : ordinary018.Verified ((63 / 65) : ℚ) := by
  decide +kernel

theorem ordinary018_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((16 / 27) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((3 / 5) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary018_verified hl hr p).trans (by norm_num)

def ordinary019 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 3], .window [0, 2, 4, 5], .window [1, 2, 4, 4], .window [2, 2, 2, 5], .window [2, 3, 4, 4, 5], .window [1, 4, 5, 5, 5, 5], .upper]
  weights := ![(53 / 68), (15 / 68), (2 / 17), (5 / 34), (15 / 68), (7 / 68), (27 / 17)]
  low := (3 / 5)
  high := (239 / 396)

theorem ordinary019_verified : ordinary019.Verified ((717 / 748) : ℚ) := by
  decide +kernel

theorem ordinary019_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((3 / 5) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((239 / 396) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary019_verified hl hr p).trans (by norm_num)

def ordinary020 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 3], .window [0, 2, 4, 5], .window [1, 2, 4, 4], .window [2, 2, 2, 5], .window [2, 3, 4, 4, 5], .window [1, 4, 5, 5, 5, 5], .upper]
  weights := ![(53 / 68), (15 / 68), (2 / 17), (5 / 34), (15 / 68), (7 / 68), (27 / 17)]
  low := (239 / 396)
  high := (175 / 288)

theorem ordinary020_verified : ordinary020.Verified ((525 / 544) : ℚ) := by
  decide +kernel

theorem ordinary020_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((239 / 396) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 288) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary020_verified hl hr p).trans (by norm_num)

def ordinary021 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 1, 2], .window [2, 3, 3, 3], .window [3, 4, 4, 5, 5, 5, 5], .window [4, 4, 4, 4, 5, 5, 5], .upper]
  weights := ![(54 / 85), (31 / 85), (31 / 170), (3 / 34), (1 / 10), (1 / 5), (267 / 170)]
  low := (175 / 288)
  high := (46 / 75)

theorem ordinary021_verified : ordinary021.Verified ((2047 / 2125) : ℚ) := by
  decide +kernel

theorem ordinary021_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((175 / 288) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 75) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary021_verified hl hr p).trans (by norm_num)

def ordinary022 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 1, 2], .window [2, 2, 5, 5, 5, 5], .window [3, 3, 4, 4, 5, 5], .window [4, 4, 4, 4, 4, 4], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 8), (3 / 16), (1 / 8), (1 / 8), (25 / 16)]
  low := (46 / 75)
  high := (101 / 162)

theorem ordinary022_verified : ordinary022.Verified ((2525 / 2592) : ℚ) := by
  decide +kernel

theorem ordinary022_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((46 / 75) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 162) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary022_verified hl hr p).trans (by norm_num)

def ordinary023 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 0, 4], .window [0, 1, 3], .window [1, 2, 4, 5, 5], .window [2, 2, 3, 5, 5], .window [2, 2, 4, 4, 5], .window [2, 3, 3, 4, 5], .upper]
  weights := ![(4 / 31), (23 / 31), (8 / 31), (2 / 31), (8 / 31), (3 / 31), (48 / 31)]
  low := (101 / 162)
  high := (175 / 279)

theorem ordinary023_verified : ordinary023.Verified ((2800 / 2883) : ℚ) := by
  decide +kernel

theorem ordinary023_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((101 / 162) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 279) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary023_verified hl hr p).trans (by norm_num)

def ordinary024 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 0, 4], .window [0, 1, 3], .window [1, 2, 4, 5, 5], .window [2, 2, 3, 5, 5], .window [2, 2, 4, 4, 5], .window [2, 3, 3, 4, 5], .upper]
  weights := ![(4 / 31), (23 / 31), (8 / 31), (2 / 31), (8 / 31), (3 / 31), (48 / 31)]
  low := (175 / 279)
  high := (23 / 36)

theorem ordinary024_verified : ordinary024.Verified ((92 / 93) : ℚ) := by
  decide +kernel

theorem ordinary024_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((175 / 279) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 36) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary024_verified hl hr p).trans (by norm_num)

def ordinary025 : OrdinaryCertificate 7 6 where
  rows := ![.window [0, 1, 3], .window [0, 2, 2], .window [1, 1, 2], .window [2, 2, 4, 5, 5, 5], .window [2, 4, 4, 4, 4, 5], .window [3, 3, 3, 4, 5, 5], .upper]
  weights := ![(13 / 15), (2 / 15), (1 / 15), (11 / 45), (8 / 45), (2 / 45), (23 / 15)]
  low := (23 / 36)
  high := (64 / 99)

theorem ordinary025_verified : ordinary025.Verified ((1472 / 1485) : ℚ) := by
  decide +kernel

theorem ordinary025_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((23 / 36) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 99) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary025_verified hl hr p).trans (by norm_num)

def ordinary026 : OrdinaryCertificate 4 6 where
  rows := ![.window [0, 1, 4, 5], .window [0, 2, 3, 5], .window [1, 2, 3, 4], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (3 / 2)]
  low := (64 / 99)
  high := (35 / 54)

theorem ordinary026_verified : ordinary026.Verified ((35 / 36) : ℚ) := by
  decide +kernel

theorem ordinary026_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((64 / 99) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((35 / 54) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary026_verified hl hr p).trans (by norm_num)

def ordinary027 : OrdinaryCertificate 5 6 where
  rows := ![.window [0, 0, 5, 5], .window [0, 2, 4, 4], .window [1, 1, 3, 5], .window [2, 2, 3, 3], .upper]
  weights := ![(1 / 4), (1 / 2), (1 / 2), (1 / 4), (3 / 2)]
  low := (35 / 54)
  high := (101 / 153)

theorem ordinary027_verified : ordinary027.Verified ((101 / 102) : ℚ) := by
  decide +kernel

theorem ordinary027_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((35 / 54) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 153) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary027_verified hl hr p).trans (by norm_num)

def ordinary028 : OrdinaryCertificate 6 6 where
  rows := ![.window [0, 0, 4], .window [0, 2, 2], .window [1, 1, 3, 5], .window [0, 2, 4, 5, 5], .window [2, 3, 3, 4, 4], .upper]
  weights := ![(1 / 4), (1 / 4), (1 / 2), (1 / 4), (1 / 4), (3 / 2)]
  low := (101 / 153)
  high := (2 / 3)

theorem ordinary028_verified : ordinary028.Verified (1 : ℚ) := by
  decide +kernel

theorem ordinary028_upper {β : ℝ} {x : Fin 6 → ℝ}
    (hl : (((101 / 153) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((2 / 3) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary028_verified hl hr p).trans (by norm_num)


def exceptional6 (β : ℝ) : Prop := (((2 / 3) : ℚ) : ℝ) ≤ β ∧ β ≤ (((37 / 54) : ℚ) : ℝ)
def layer6Grid : OrdinaryChoiceGrid 16 6 exceptional6 where
  boundary := ![(37 / 63), (175 / 297), (23 / 39), (101 / 171), (16 / 27), (3 / 5), (239 / 396), (175 / 288), (46 / 75), (101 / 162), (175 / 279), (23 / 36), (64 / 99), (35 / 54), (101 / 153), (2 / 3), (37 / 54)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact Or.inl (ordinary014_upper hl hr p)
    · exact Or.inl (ordinary015_upper hl hr p)
    · exact Or.inl (ordinary016_upper hl hr p)
    · exact Or.inl (ordinary017_upper hl hr p)
    · exact Or.inl (ordinary018_upper hl hr p)
    · exact Or.inl (ordinary019_upper hl hr p)
    · exact Or.inl (ordinary020_upper hl hr p)
    · exact Or.inl (ordinary021_upper hl hr p)
    · exact Or.inl (ordinary022_upper hl hr p)
    · exact Or.inl (ordinary023_upper hl hr p)
    · exact Or.inl (ordinary024_upper hl hr p)
    · exact Or.inl (ordinary025_upper hl hr p)
    · exact Or.inl (ordinary026_upper hl hr p)
    · exact Or.inl (ordinary027_upper hl hr p)
    · exact Or.inl (ordinary028_upper hl hr p)
    · exact Or.inr (⟨hl,hr⟩)

theorem layer6_ordinary_upper {β : ℝ} {x : Fin 6→ℝ}
    (hl : (((37 / 63) : ℚ) : ℝ)≤β) (hr : β≤(((37 / 54) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i,x i)≤1 ∨ exceptional6 β :=
  layer6Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates.FiveSeven
