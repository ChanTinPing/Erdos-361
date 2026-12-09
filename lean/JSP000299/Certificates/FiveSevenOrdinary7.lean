import JSP000299.Certificates.OrdinaryChoiceGrid

open scoped BigOperators
namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def ordinary029 : OrdinaryCertificate 8 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [1, 3, 5, 6, 6], .window [1, 5, 5, 5, 5], .window [2, 3, 4, 6, 6], .upper]
  weights := ![(21 / 38), (17 / 38), (1 / 19), (1 / 19), (1 / 19), (9 / 38), (17 / 38), (35 / 19)]
  low := (37 / 72)
  high := (175 / 333)

theorem ordinary029_verified : ordinary029.Verified ((6125 / 6327) : ℚ) := by
  decide +kernel

theorem ordinary029_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((37 / 72) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 333) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary029_verified hl hr p).trans (by norm_num)

def ordinary030 : OrdinaryCertificate 8 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [2, 3, 4, 4], .window [4, 4, 5, 5, 6, 6, 6], .window [5, 5, 5, 5, 5, 5, 6], .upper]
  weights := ![(47 / 152), (105 / 152), (21 / 76), (21 / 152), (5 / 152), (5 / 16), (1 / 16), (277 / 152)]
  low := (175 / 333)
  high := (46 / 87)

theorem ordinary030_verified : ordinary030.Verified ((6371 / 6612) : ℚ) := by
  decide +kernel

theorem ordinary030_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((175 / 333) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 87) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary030_verified hl hr p).trans (by norm_num)

def ordinary031 : OrdinaryCertificate 8 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 1, 3], .window [1, 2, 2], .window [1, 3, 6, 6, 6, 6], .window [3, 4, 4, 5, 6, 6], .window [3, 5, 5, 5, 5, 5], .upper]
  weights := ![(44 / 81), (37 / 81), (2 / 81), (22 / 81), (11 / 81), (37 / 162), (25 / 162), (49 / 27)]
  low := (46 / 87)
  high := (101 / 189)

theorem ordinary031_verified : ordinary031.Verified ((707 / 729) : ℚ) := by
  decide +kernel

theorem ordinary031_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((46 / 87) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 189) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary031_verified hl hr p).trans (by norm_num)

def ordinary032 : OrdinaryCertificate 6 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 2, 5, 6, 6], .window [1, 3, 5, 5, 6], .window [4, 4, 4, 4, 4], .upper]
  weights := ![(1 / 3), (2 / 3), (1 / 3), (1 / 3), (2 / 15), (9 / 5)]
  low := (101 / 189)
  high := (313 / 585)

theorem ordinary032_verified : ordinary032.Verified ((313 / 325) : ℚ) := by
  decide +kernel

theorem ordinary032_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((101 / 189) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((313 / 585) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary032_verified hl hr p).trans (by norm_num)

def ordinary033 : OrdinaryCertificate 6 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 2, 5, 6, 6], .window [1, 3, 5, 5, 6], .window [4, 4, 4, 4, 4], .upper]
  weights := ![(1 / 3), (2 / 3), (1 / 3), (1 / 3), (2 / 15), (9 / 5)]
  low := (313 / 585)
  high := (175 / 324)

theorem ordinary033_verified : ordinary033.Verified ((35 / 36) : ℚ) := by
  decide +kernel

theorem ordinary033_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((313 / 585) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((175 / 324) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary033_verified hl hr p).trans (by norm_num)

def ordinary034 : OrdinaryCertificate 8 7 where
  rows := ![.window [0, 1, 4], .window [0, 2, 3], .window [1, 2, 2], .window [0, 3, 5, 6, 6], .window [2, 3, 4, 5, 6], .window [3, 3, 3, 5, 6], .window [5, 5, 5, 5, 5, 5, 5], .upper]
  weights := ![(17 / 25), (1 / 25), (8 / 25), (7 / 25), (8 / 25), (3 / 25), (1 / 25), (9 / 5)]
  low := (175 / 324)
  high := (64 / 117)

theorem ordinary034_verified : ordinary034.Verified ((64 / 65) : ℚ) := by
  decide +kernel

theorem ordinary034_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((175 / 324) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((64 / 117) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary034_verified hl hr p).trans (by norm_num)

def ordinary035 : OrdinaryCertificate 7 7 where
  rows := ![.window [0, 1, 5, 6], .window [0, 4, 4, 4], .window [1, 3, 4, 4], .window [2, 2, 2, 6], .window [2, 2, 3, 5], .window [3, 3, 3, 3], .upper]
  weights := ![(4 / 5), (1 / 5), (1 / 5), (1 / 5), (1 / 5), (3 / 20), (7 / 4)]
  low := (64 / 117)
  high := (23 / 42)

theorem ordinary035_verified : ordinary035.Verified ((23 / 24) : ℚ) := by
  decide +kernel

theorem ordinary035_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((64 / 117) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((23 / 42) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary035_verified hl hr p).trans (by norm_num)

def ordinary036 : OrdinaryCertificate 6 7 where
  rows := ![.window [0, 1, 5, 6], .window [0, 4, 4, 4], .window [1, 2, 4, 5], .window [2, 2, 2, 6], .window [3, 3, 3, 3], .upper]
  weights := ![(3 / 4), (1 / 4), (1 / 4), (1 / 4), (1 / 4), (7 / 4)]
  low := (23 / 42)
  high := (5 / 9)

theorem ordinary036_verified : ordinary036.Verified ((35 / 36) : ℚ) := by
  decide +kernel

theorem ordinary036_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((23 / 42) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((5 / 9) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary036_verified hl hr p).trans (by norm_num)

def ordinary037 : OrdinaryCertificate 5 7 where
  rows := ![.window [0, 2, 4, 6], .window [0, 2, 5, 5], .window [1, 1, 4, 6], .window [3, 3, 3, 3], .upper]
  weights := ![(1 / 2), (1 / 2), (1 / 2), (1 / 4), (7 / 4)]
  low := (5 / 9)
  high := (101 / 180)

theorem ordinary037_verified : ordinary037.Verified ((707 / 720) : ℚ) := by
  decide +kernel

theorem ordinary037_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((5 / 9) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((101 / 180) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary037_verified hl hr p).trans (by norm_num)

def ordinary038 : OrdinaryCertificate 4 7 where
  rows := ![.window [0, 1, 5, 6], .window [2, 2, 4, 4], .window [3, 3, 3, 3], .upper]
  weights := ![1, (1 / 2), (1 / 4), (7 / 4)]
  low := (101 / 180)
  high := (46 / 81)

theorem ordinary038_verified : ordinary038.Verified ((161 / 162) : ℚ) := by
  decide +kernel

theorem ordinary038_upper {β : ℝ} {x : Fin 7 → ℝ}
    (hl : (((101 / 180) : ℚ) : ℝ) ≤ β) (hr : β ≤ (((46 / 81) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 :=
  (OrdinaryCertificate.sound ordinary038_verified hl hr p).trans (by norm_num)


def exceptional7 (β : ℝ) : Prop := (((46 / 81) : ℚ) : ℝ) ≤ β ∧ β ≤ (((37 / 63) : ℚ) : ℝ)
def layer7Grid : OrdinaryChoiceGrid 11 7 exceptional7 where
  boundary := ![(37 / 72), (175 / 333), (46 / 87), (101 / 189), (313 / 585), (175 / 324), (64 / 117), (23 / 42), (5 / 9), (101 / 180), (46 / 81), (37 / 63)]
  checked i := by
    intro β x hl hr p
    fin_cases i
    · exact Or.inl (ordinary029_upper hl hr p)
    · exact Or.inl (ordinary030_upper hl hr p)
    · exact Or.inl (ordinary031_upper hl hr p)
    · exact Or.inl (ordinary032_upper hl hr p)
    · exact Or.inl (ordinary033_upper hl hr p)
    · exact Or.inl (ordinary034_upper hl hr p)
    · exact Or.inl (ordinary035_upper hl hr p)
    · exact Or.inl (ordinary036_upper hl hr p)
    · exact Or.inl (ordinary037_upper hl hr p)
    · exact Or.inl (ordinary038_upper hl hr p)
    · exact Or.inr (⟨hl,hr⟩)

theorem layer7_ordinary_upper {β : ℝ} {x : Fin 7→ℝ}
    (hl : (((37 / 72) : ℚ) : ℝ)≤β) (hr : β≤(((37 / 63) : ℚ) : ℝ))
    (p : OrdinaryProfile β x) : (∑ i,x i)≤1 ∨ exceptional7 β :=
  layer7Grid.profileBound (by decide) hl hr p

end JSP000299.Certificates.FiveSeven
