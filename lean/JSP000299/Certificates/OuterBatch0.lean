import JSP000299.Certificates.OuterRules
import JSP000299.Certificates.OuterLow00

open scoped BigOperators Matrix

namespace JSP000299.Certificates

theorem outerLow00_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((37 / 45) : ℝ) ≤ β) (hhi : β ≤ ((2411 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow00.value x ≤ ((4822 / 4875) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row1 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row2 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 3, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 1 * x 3 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [10, 12, 12, 12, 12, 13] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 10 + 4 * x 12 + 1 * x 13 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  apply outerLow00_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow00] using hlo
  · simpa [outerLow00] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow00, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow00, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow00, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow00, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow00, Fin.sum_univ_succ] <;> linarith! only [row4]

/-- Authentic rational dual from outer 37/84 chamber Low #1.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow01 : AffineDual 8 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![(-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
            ![0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, 0, 0, 0, (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(6 / 5), (2 / 5), (2 / 5), (2 / 5), (2 / 5), (1 / 5), (1 / 5), (6 / 5)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2411 / 2925)
  high := (2417 / 2925)

theorem outerLow01_verified : outerLow01.Verified (4834 / 4875) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow01_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow01.Feasible β x) : outerLow01.value x ≤ (4834 / 4875) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow01_verified h)

theorem outerLow01_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2411 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2417 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow01.value x ≤ ((4834 / 4875) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (8 : Fin 15) ≤ 9 by decide)
  have row1 : (-1) * x 8 + 1 * x 9 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (9 : Fin 15) ≤ 10 by decide)
  have row2 : (-1) * x 9 + 1 * x 10 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row3 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row4 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.sublevel [8, 12] 0 (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : (-1) * x 0 + 1 * x 8 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.sublevel [12, 12] 4 (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : (-1) * x 4 + 2 * x 12 ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  have raw7 := p.window [0, 3, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 1 * x 0 + 1 * x 3 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  apply outerLow01_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow01] using hlo
  · simpa [outerLow01] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow01, Fin.sum_univ_succ] <;> linarith! only [row7]

/-- Authentic rational dual from outer 37/84 chamber Low #2.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow02 : AffineDual 7 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 3), (1 / 2), (1 / 3), (1 / 6), (1 / 3), (1 / 3), (1 / 3)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2417 / 2925)
  high := (2423 / 2925)

theorem outerLow02_verified : outerLow02.Verified (16961 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow02_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow02.Feasible β x) : outerLow02.value x ≤ (16961 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow02_verified h)

theorem outerLow02_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2417 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2423 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow02.value x ≤ ((16961 / 17550) : ℝ) := by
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
  have raw3 := p.window [7, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 7 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 7, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 0 + 1 * x 7 + 2 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerLow02_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow02] using hlo
  · simpa [outerLow02] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow02, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber Low #3.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow03 : AffineDual 7 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 3), (1 / 4), (7 / 12), (1 / 4), (1 / 3), (1 / 12), (1 / 2)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2423 / 2925)
  high := (2429 / 2925)

theorem outerLow03_verified : outerLow03.Verified (17003 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow03_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow03.Feasible β x) : outerLow03.value x ≤ (17003 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow03_verified h)

theorem outerLow03_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2423 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2429 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow03.value x ≤ ((17003 / 17550) : ℝ) := by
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
  have raw3 := p.window [7, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 7 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [11, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 11 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerLow03_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow03] using hlo
  · simpa [outerLow03] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow03, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber Low #4.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow04 : AffineDual 5 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0]
  weight := ![1, (1 / 6), (1 / 6), 1, (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2429 / 2925)
  high := (487 / 585)

theorem outerLow04_verified : outerLow04.Verified (3409 / 3510) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow04_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow04.Feasible β x) : outerLow04.value x ≤ (3409 / 3510) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow04_verified h)

theorem outerLow04_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2429 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((487 / 585) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow04.value x ≤ ((3409 / 3510) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row1 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (11 : Fin 15) ≤ 12 by decide)
  have row2 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 3, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 1 * x 3 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [10, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 10 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  apply outerLow04_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow04] using hlo
  · simpa [outerLow04] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow04, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow04, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow04, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow04, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow04, Fin.sum_univ_succ] <;> linarith! only [row4]

/-- Authentic rational dual from outer 37/84 chamber Low #5.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow05 : AffineDual 7 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1), 0, (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 6), (1 / 4), (3 / 4), (1 / 4), (5 / 12), (1 / 4), (1 / 2)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (487 / 585)
  high := (2441 / 2925)

theorem outerLow05_verified : outerLow05.Verified (17087 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow05_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow05.Feasible β x) : outerLow05.value x ≤ (17087 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow05_verified h)

theorem outerLow05_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((487 / 585) : ℝ) ≤ β) (hhi : β ≤ ((2441 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow05.value x ≤ ((17087 / 17550) : ℝ) := by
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
  have raw3 := p.window [7, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 7 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.sublevel [11, 12] 3 (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : (-1) * x 3 + 1 * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerLow05_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow05] using hlo
  · simpa [outerLow05] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow05, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber Low #6.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow06 : AffineDual 8 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0, 0]
  weight := ![(1 / 3), (1 / 4), (1 / 12), (7 / 12), (1 / 4), (1 / 3), (1 / 2), (1 / 12)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2441 / 2925)
  high := (2447 / 2925)

theorem outerLow06_verified : outerLow06.Verified (17129 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow06_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow06.Feasible β x) : outerLow06.value x ≤ (17129 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow06_verified h)

theorem outerLow06_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2441 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2447 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow06.value x ≤ ((17129 / 17550) : ℝ) := by
  have raw0 := p.mono (show (3 : Fin 15) ≤ 4 by decide)
  have row0 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row1 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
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
  have raw4 := p.window [7, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 7 + 3 * x 8 + (-1) * β ≤ 0 := by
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
  have raw7 := p.window [10, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row7 : 1 * x 10 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw7 ⊢
    linarith only [raw7]
  apply outerLow06_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow06] using hlo
  · simpa [outerLow06] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row6]
  · norm_num [outerLow06, Fin.sum_univ_succ] <;> linarith! only [row7]

/-- Authentic rational dual from outer 37/84 chamber Low #7.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow07 : AffineDual 7 15 where
  coeff := ![![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0, 0, 0]
  weight := ![(5 / 12), (1 / 4), (1 / 2), (1 / 4), (1 / 6), (1 / 4), (1 / 2)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2447 / 2925)
  high := (2453 / 2925)

theorem outerLow07_verified : outerLow07.Verified (17171 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow07_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow07.Feasible β x) : outerLow07.value x ≤ (17171 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow07_verified h)

theorem outerLow07_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2447 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2453 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow07.value x ≤ ((17171 / 17550) : ℝ) := by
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
  have raw3 := p.window [7, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 7 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [3, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 3 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [3, 4, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 1 * x 3 + 1 * x 4 + 2 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 11] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 11 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerLow07_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow07] using hlo
  · simpa [outerLow07] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerLow07, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber Low #8.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow08 : AffineDual 5 15 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0]]
  betaCoeff := ![0, 0, 0, (-1), (-1)]
  rhs := ![0, 0, 0, 0, 0]
  weight := ![1, (1 / 6), (1 / 6), 1, (1 / 6)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
  low := (2453 / 2925)
  high := (2459 / 2925)

theorem outerLow08_verified : outerLow08.Verified (17213 / 17550) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow08_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow08.Feasible β x) : outerLow08.value x ≤ (17213 / 17550) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow08_verified h)

theorem outerLow08_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2453 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((2459 / 2925) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow08.value x ≤ ((17213 / 17550) : ℝ) := by
  have raw0 := p.mono (show (7 : Fin 15) ≤ 8 by decide)
  have row0 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (10 : Fin 15) ≤ 11 by decide)
  have row1 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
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
  have raw4 := p.window [10, 12, 12, 12, 12, 12] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 10 + 5 * x 12 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  apply outerLow08_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow08] using hlo
  · simpa [outerLow08] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow08, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow08, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow08, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow08, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow08, Fin.sum_univ_succ] <;> linarith! only [row4]

/-- Authentic rational dual from outer 37/84 chamber Low #9.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerLow09 : AffineDual 6 15 where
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
  low := (2459 / 2925)
  high := (493 / 585)

theorem outerLow09_verified : outerLow09.Verified (3451 / 3510) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerLow09_upper {β : ℝ} {x : Fin 15 → ℝ}
    (h : outerLow09.Feasible β x) : outerLow09.value x ≤ (3451 / 3510) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerLow09_verified h)

theorem outerLow09_profileBound {β : ℝ} {x : Fin 15 → ℝ}
    (hlo : ((2459 / 2925) : ℝ) ≤ β) (hhi : β ≤ ((493 / 585) : ℝ))
    (p : QuarterWindowProfile β x) : outerLow09.value x ≤ ((3451 / 3510) : ℝ) := by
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
  apply outerLow09_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerLow09] using hlo
  · simpa [outerLow09] using hhi
  intro j
  fin_cases j
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerLow09, Fin.sum_univ_succ] <;> linarith! only [row5]

end JSP000299.Certificates
