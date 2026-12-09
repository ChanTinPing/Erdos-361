import JSP000299.Certificates.OuterRules

open scoped BigOperators Matrix

namespace JSP000299.Certificates

/-- Authentic rational dual from outer 37/84 chamber Low #10.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow10 : AffineDual 8 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(7 / 9), (1 / 18), (1 / 18), (1 / 9), (7 / 9), (1 / 18), (1 / 9), (2 / 9)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (493 / 585)
  high := (2471 / 2925)

theorem outerLow10_verified : outerLow10.Verified (17297 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow10_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow10.Feasible β x) : outerLow10.value x ≤ (17297 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow10_verified h)

theorem outerLow10_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((493 / 585) : ℝ) ≤ β) (hhi : β ≤ ((2471 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow10.value x ≤ ((17297 / 17550) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 15) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 3, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 1 * x 3 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [6, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 6 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [4, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 1 * x 4 + 4 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  apply outerLow10_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow10] using hlo
  · simpa [outerLow10] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow10, Fin.sum_univ_succ] <;> linarith! only [row7]

/-- Authentic rational dual from outer 37/84 chamber Low #11.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow11 : AffineDual 6 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0]
  weight := ![1, (1 / 6), (1 / 6), (1 / 6), 1, (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2471 / 2925)
  high := (2477 / 2925)

theorem outerLow11_verified : outerLow11.Verified (17339 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow11_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow11.Feasible β x) : outerLow11.value x ≤ (17339 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow11_verified h)

theorem outerLow11_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2471 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2477 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow11.value x ≤ ((17339 / 17550) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (9 : Fin 15) ≤ 10 by decide)
  have row1 : (-1) * x 9 + 1 * x 10 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row2 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 3, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 1 * x 3 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [9, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 9 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  apply outerLow11_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow11] using hlo
  · simpa [outerLow11] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow11, Fin.sum_univ_succ] <;> linarith! only [row5]

/-- Authentic rational dual from outer 37/84 chamber Low #12.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow12 : AffineDual 8 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 3), (1 / 2), (1 / 2), (1 / 3), (1 / 6), (1 / 3), (1 / 3), (1 / 3)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2477 / 2925)
  high := (191 / 225)

theorem outerLow12_verified : outerLow12.Verified (1337 / 1350) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow12_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow12.Feasible β x) : outerLow12.value x ≤ (1337 / 1350) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow12_verified h)

theorem outerLow12_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2477 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((191 / 225) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow12.value x ≤ ((1337 / 1350) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 15) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [6, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 6 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 6, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 1 * x 0 + 1 * x 6 + 2 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  apply outerLow12_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow12] using hlo
  · simpa [outerLow12] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow12, Fin.sum_univ_succ] <;> linarith! only [row7]

/-- Authentic rational dual from outer 37/84 chamber Low #13.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow13 : AffineDual 8 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 3), (1 / 3), (2 / 3), (1 / 3), (1 / 6), (1 / 3), (1 / 3), (1 / 3)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (191 / 225)
  high := (2489 / 2925)

theorem outerLow13_verified : outerLow13.Verified (17423 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow13_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow13.Feasible β x) : outerLow13.value x ≤ (17423 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow13_verified h)

theorem outerLow13_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((191 / 225) : ℝ) ≤ β) (hhi : β ≤ ((2489 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow13.value x ≤ ((17423 / 17550) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 15) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [7, 7, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 2 * x 7 + 2 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 6, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 1 * x 0 + 1 * x 6 + 2 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  apply outerLow13_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow13] using hlo
  · simpa [outerLow13] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow13, Fin.sum_univ_succ] <;> linarith! only [row7]

/-- Authentic rational dual from outer 37/84 chamber Low #14.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow14 : AffineDual 6 15 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0]
  weight := ![1, (1 / 6), (1 / 6), (1 / 6), 1, (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2489 / 2925)
  high := (499 / 585)

theorem outerLow14_verified : outerLow14.Verified (3493 / 3510) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow14_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow14.Feasible β x) : outerLow14.value x ≤ (3493 / 3510) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow14_verified h)

theorem outerLow14_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2489 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((499 / 585) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow14.value x ≤ ((3493 / 3510) : ℝ) := by
  have raw0 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row0 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (9 : Fin 15) ≤ 10 by decide)
  have row1 : (-1) * x 9 + 1 * x 10 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row2 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 4, 7] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 1 * x 4 + 1 * x 7 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [9, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 9 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  apply outerLow14_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow14] using hlo
  · simpa [outerLow14] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow14, Fin.sum_univ_succ] <;> linarith! only [row5]

/-- Authentic rational dual from outer 37/84 chamber Low #15.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow15 : AffineDual 9 15 where
  coeff := ![![(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, 0, 0, (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 6), (1 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6), (5 / 6), (1 / 6), (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (499 / 585)
  high := (2501 / 2925)

theorem outerLow15_verified : outerLow15.Verified (17507 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow15_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow15.Feasible β x) : outerLow15.value x ≤ (17507 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow15_verified h)

theorem outerLow15_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((499 / 585) : ℝ) ≤ β) (hhi : β ≤ ((2501 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow15.value x ≤ ((17507 / 17550) : ℝ) := by
  have raw0 := p.mono (show (0 : Fin 15) ≤ 1 by decide)
  have row0 : (-1) * x 0 + 1 * x 1 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (1 : Fin 15) ≤ 2 by decide)
  have row1 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (2 : Fin 15) ≤ 3 by decide)
  have row2 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row3 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row4 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row5 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 4, 7] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 0 + 1 * x 4 + 1 * x 7 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  have raw8 := p.window [8, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row8 : 1 * x 8 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw8 ⊢
    linarith only [raw8]
  apply outerLow15_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow15] using hlo
  · simpa [outerLow15] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row7]
  · norm_num [outerLow15, Fin.sum_univ_succ] <;> linarith! only [row8]

/-- Authentic rational dual from outer 37/84 chamber Low #16.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow16 : AffineDual 9 15 where
  coeff := ![![(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, 0, 0, (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 6), (1 / 6), (1 / 6), (1 / 6), (5 / 6), (1 / 6), (5 / 6), (1 / 6), (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2501 / 2925)
  high := (2507 / 2925)

theorem outerLow16_verified : outerLow16.Verified (17549 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow16_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow16.Feasible β x) : outerLow16.value x ≤ (17549 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow16_verified h)

theorem outerLow16_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2501 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2507 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow16.value x ≤ ((17549 / 17550) : ℝ) := by
  have raw0 := p.mono (show (0 : Fin 15) ≤ 1 by decide)
  have row0 : (-1) * x 0 + 1 * x 1 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (1 : Fin 15) ≤ 2 by decide)
  have row1 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (2 : Fin 15) ≤ 3 by decide)
  have row2 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row3 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row4 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row5 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 4, 7] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 0 + 1 * x 4 + 1 * x 7 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  have raw8 := p.window [8, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row8 : 1 * x 8 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw8 ⊢
    linarith only [raw8]
  apply outerLow16_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow16] using hlo
  · simpa [outerLow16] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row7]
  · norm_num [outerLow16, Fin.sum_univ_succ] <;> linarith! only [row8]

/-- Authentic rational dual from outer 37/84 chamber Low #17.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow17 : AffineDual 7 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0]
  weight := ![(2 / 33), (9 / 11), (1 / 11), (9 / 11), (1 / 11), (2 / 11), (2 / 33)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2507 / 2925)
  high := (2513 / 2925)

theorem outerLow17_verified : outerLow17.Verified (95494 / 96525) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow17_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow17.Feasible β x) : outerLow17.value x ≤ (95494 / 96525) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow17_verified h)

theorem outerLow17_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2507 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2513 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow17.value x ≤ ((95494 / 96525) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row1 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row2 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 4, 7] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 1 * x 4 + 1 * x 7 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [8, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 8 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerLow17_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow17] using hlo
  · simpa [outerLow17] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow17, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber Low #18.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow18 : AffineDual 10 15 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(2 / 19), (2 / 19), 1, (17 / 19), (1 / 19), (1 / 19), (17 / 19), (1 / 19), (2 / 19), (2 / 19)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2513 / 2925)
  high := (2519 / 2925)

theorem outerLow18_verified : outerLow18.Verified (55418 / 55575) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow18_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow18.Feasible β x) : outerLow18.value x ≤ (55418 / 55575) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow18_verified h)

theorem outerLow18_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2513 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2519 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow18.value x ≤ ((55418 / 55575) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 15) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 15) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row3 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row4 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row5 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 3, 7] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 0 + 1 * x 3 + 1 * x 7 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 0, 10] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 2 * x 0 + 1 * x 10 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  have raw8 := p.window [1, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row8 : 1 * x 1 + 4 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw8 ⊢
    linarith only [raw8]
  have raw9 := p.window [8, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row9 : 1 * x 8 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw9 ⊢
    linarith only [raw9]
  apply outerLow18_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow18] using hlo
  · simpa [outerLow18] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row7]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row8]
  · norm_num [outerLow18, Fin.sum_univ_succ] <;> linarith! only [row9]

/-- Authentic rational dual from outer 37/84 chamber Low #19.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow19 : AffineDual 10 15 where
  coeff := ![![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0],
            ![0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(2 / 33), (2 / 33), (9 / 11), (9 / 11), (1 / 11), (1 / 11), (9 / 11), (1 / 11), (2 / 11), (2 / 33)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2519 / 2925)
  high := (101 / 117)

theorem outerLow19_verified : outerLow19.Verified (3838 / 3861) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow19_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow19.Feasible β x) : outerLow19.value x ≤ (3838 / 3861) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow19_verified h)

theorem outerLow19_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2519 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((101 / 117) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow19.value x ≤ ((3838 / 3861) : ℝ) := by
  have raw0 := p.mono (show (2 : Fin 15) ≤ 3 by decide)
  have row0 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row1 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (6 : Fin 15) ≤ 7 by decide)
  have row2 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row3 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row4 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row5 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 4, 6] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 0 + 1 * x 4 + 1 * x 6 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 0, 10] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 2 * x 0 + 1 * x 10 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  have raw8 := p.window [8, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row8 : 1 * x 8 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw8 ⊢
    linarith only [raw8]
  have raw9 := p.window [2, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row9 : 1 * x 2 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw9 ⊢
    linarith only [raw9]
  apply outerLow19_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow19] using hlo
  · simpa [outerLow19] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row7]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row8]
  · norm_num [outerLow19, Fin.sum_univ_succ] <;> linarith! only [row9]

end JSP000299.Certificates
