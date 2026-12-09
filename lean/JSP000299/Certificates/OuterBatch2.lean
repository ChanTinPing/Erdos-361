import JSP000299.Certificates.OuterRules
import JSP000299.Certificates.OuterHigh00

open scoped BigOperators Matrix

namespace JSP000299.Certificates

theorem outerHigh00_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : (1 : ℝ) ≤ β) (hhi : β ≤ ((721 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh00.value x ≤ ((229 / 234) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 13) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 13) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 13) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 3 6 (by decide)
  have row3 : 1 * x 12 + (3 / 2) * β ≤ (14 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ))
        ≤ ((14 / 9) : ℝ) - ((3 / 2) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [1, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 1 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh00_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh00] using hlo
  · simpa [outerHigh00] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh00, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #1.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh01 : AffineDual 7 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0]]
  betaCoeff := ![0, 0, (3 / 2), 0, (-1), (-1), (-1)]
  rhs := ![0, 0, (14 / 9), 0, 0, 0, 0]
  weight := ![(3 / 16), (3 / 16), (13 / 16), (3 / 16), (1 / 2), (1 / 4), (3 / 16)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (721 / 720)
  high := (361 / 360)

theorem outerHigh01_verified : outerHigh01.Verified (22631 / 23040) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh01_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh01.Feasible β x) : outerHigh01.value x ≤ (22631 / 23040) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh01_verified h)

theorem outerHigh01_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((721 / 720) : ℝ) ≤ β) (hhi : β ≤ ((361 / 360) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh01.value x ≤ ((22631 / 23040) : ℝ) := by
  have raw0 := p.mono (show (9 : Fin 13) ≤ 10 by decide)
  have row0 : (-1) * x 9 + 1 * x 10 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (10 : Fin 13) ≤ 11 by decide)
  have row1 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.endpoint 12 3 6 (by decide)
  have row2 : 1 * x 12 + (3 / 2) * β ≤ (14 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ))
        ≤ ((14 / 9) : ℝ) - ((3 / 2) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw2.trans hb]
  have raw3 := p.mono (show (11 : Fin 13) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [8, 8, 8, 8, 9] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 4 * x 8 + 1 * x 9 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh01_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh01] using hlo
  · simpa [outerHigh01] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh01, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #2.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh02 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (3 / 2), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (14 / 9), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (361 / 360)
  high := (241 / 240)

theorem outerHigh02_verified : outerHigh02.Verified (1829 / 1872) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh02_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh02.Feasible β x) : outerHigh02.value x ≤ (1829 / 1872) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh02_verified h)

theorem outerHigh02_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((361 / 360) : ℝ) ≤ β) (hhi : β ≤ ((241 / 240) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh02.value x ≤ ((1829 / 1872) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 13) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 13) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 13) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 3 6 (by decide)
  have row3 : 1 * x 12 + (3 / 2) * β ≤ (14 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ))
        ≤ ((14 / 9) : ℝ) - ((3 / 2) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [1, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 1 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh02_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh02] using hlo
  · simpa [outerHigh02] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh02, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #3.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh03 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (3 / 2), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (14 / 9), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (241 / 240)
  high := (181 / 180)

theorem outerHigh03_verified : outerHigh03.Verified (3655 / 3744) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh03_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh03.Feasible β x) : outerHigh03.value x ≤ (3655 / 3744) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh03_verified h)

theorem outerHigh03_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((241 / 240) : ℝ) ≤ β) (hhi : β ≤ ((181 / 180) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh03.value x ≤ ((3655 / 3744) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 13) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 13) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 13) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 3 6 (by decide)
  have row3 : 1 * x 12 + (3 / 2) * β ≤ (14 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ))
        ≤ ((14 / 9) : ℝ) - ((3 / 2) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [1, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 1 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh03_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh03] using hlo
  · simpa [outerHigh03] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh03, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #4.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh04 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (3 / 2), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (14 / 9), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (181 / 180)
  high := (145 / 144)

theorem outerHigh04_verified : outerHigh04.Verified (913 / 936) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh04_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh04.Feasible β x) : outerHigh04.value x ≤ (913 / 936) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh04_verified h)

theorem outerHigh04_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((181 / 180) : ℝ) ≤ β) (hhi : β ≤ ((145 / 144) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh04.value x ≤ ((913 / 936) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 13) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 13) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 13) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 3 6 (by decide)
  have row3 : 1 * x 12 + (3 / 2) * β ≤ (14 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (3 : ℝ) * β) / (6 : ℝ))
        ≤ ((14 / 9) : ℝ) - ((3 / 2) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [1, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 1 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh04_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh04] using hlo
  · simpa [outerHigh04] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh04, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #5.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh05 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (19 / 7), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (25 / 9), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (145 / 144)
  high := (121 / 120)

theorem outerHigh05_verified : outerHigh05.Verified (4255 / 4368) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh05_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh05.Feasible β x) : outerHigh05.value x ≤ (4255 / 4368) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh05_verified h)

theorem outerHigh05_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((145 / 144) : ℝ) ≤ β) (hhi : β ≤ ((121 / 120) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh05.value x ≤ ((4255 / 4368) : ℝ) := by
  have raw0 := p.mono (show (1 : Fin 13) ≤ 2 by decide)
  have row0 : (-1) * x 1 + 1 * x 2 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (2 : Fin 13) ≤ 3 by decide)
  have row1 : (-1) * x 2 + 1 * x 3 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (3 : Fin 13) ≤ 4 by decide)
  have row2 : (-1) * x 3 + 1 * x 4 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 2 7 (by decide)
  have row3 : 1 * x 12 + (19 / 7) * β ≤ (25 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ))
        ≤ ((25 / 9) : ℝ) - ((19 / 7) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [1, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 1 * x 1 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh05_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh05] using hlo
  · simpa [outerHigh05] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh05, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #6.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh06 : AffineDual 7 13 where
  coeff := ![![0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (19 / 7), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (25 / 9), 0, 0, 0]
  weight := ![(3 / 8), (3 / 8), (9 / 16), 1, (1 / 2), (3 / 16), (1 / 4)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (121 / 120)
  high := (727 / 720)

theorem outerHigh06_verified : outerHigh06.Verified (39763 / 40320) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh06_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh06.Feasible β x) : outerHigh06.value x ≤ (39763 / 40320) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh06_verified h)

theorem outerHigh06_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((121 / 120) : ℝ) ≤ β) (hhi : β ≤ ((727 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh06.value x ≤ ((39763 / 40320) : ℝ) := by
  have raw0 := p.mono (show (5 : Fin 13) ≤ 6 by decide)
  have row0 : (-1) * x 5 + 1 * x 6 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 13) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 13) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 2 7 (by decide)
  have row3 : 1 * x 12 + (19 / 7) * β ≤ (25 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ))
        ≤ ((25 / 9) : ℝ) - ((19 / 7) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [5, 5, 7, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 5 + 1 * x 7 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh06_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh06] using hlo
  · simpa [outerHigh06] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh06, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #7.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh07 : AffineDual 7 13 where
  coeff := ![![0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (19 / 7), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (25 / 9), 0, 0, 0]
  weight := ![(3 / 8), (3 / 8), (9 / 16), 1, (1 / 2), (3 / 16), (1 / 4)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (727 / 720)
  high := (91 / 90)

theorem outerHigh07_verified : outerHigh07.Verified (79327 / 80640) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh07_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh07.Feasible β x) : outerHigh07.value x ≤ (79327 / 80640) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh07_verified h)

theorem outerHigh07_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((727 / 720) : ℝ) ≤ β) (hhi : β ≤ ((91 / 90) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh07.value x ≤ ((79327 / 80640) : ℝ) := by
  have raw0 := p.mono (show (5 : Fin 13) ≤ 6 by decide)
  have row0 : (-1) * x 5 + 1 * x 6 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 13) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 13) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 2 7 (by decide)
  have row3 : 1 * x 12 + (19 / 7) * β ≤ (25 / 9) := by
    have hb : max (((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ))
        ≤ ((25 / 9) : ℝ) - ((19 / 7) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [5, 5, 7, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 5 + 1 * x 7 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh07_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh07] using hlo
  · simpa [outerHigh07] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh07, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #8.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh08 : AffineDual 7 13 where
  coeff := ![![0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (9 / 7), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (4 / 3), 0, 0, 0]
  weight := ![(3 / 8), (3 / 8), (9 / 16), 1, (1 / 2), (3 / 16), (1 / 4)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (91 / 90)
  high := (81 / 80)

theorem outerHigh08_verified : outerHigh08.Verified (157 / 160) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh08_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh08.Feasible β x) : outerHigh08.value x ≤ (157 / 160) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh08_verified h)

theorem outerHigh08_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((91 / 90) : ℝ) ≤ β) (hhi : β ≤ ((81 / 80) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh08.value x ≤ ((157 / 160) : ℝ) := by
  have raw0 := p.mono (show (5 : Fin 13) ≤ 6 by decide)
  have row0 : (-1) * x 5 + 1 * x 6 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (6 : Fin 13) ≤ 7 by decide)
  have row1 : (-1) * x 6 + 1 * x 7 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.mono (show (7 : Fin 13) ≤ 8 by decide)
  have row2 : (-1) * x 7 + 1 * x 8 ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.endpoint 12 2 7 (by decide)
  have row3 : 1 * x 12 + (9 / 7) * β ≤ (4 / 3) := by
    have hb : max (((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ))
        ≤ ((4 / 3) : ℝ) - ((9 / 7) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw3.trans hb]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [5, 5, 7, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 5 + 1 * x 7 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh08_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh08] using hlo
  · simpa [outerHigh08] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh08, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #9.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh09 : AffineDual 7 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0]]
  betaCoeff := ![0, 0, (9 / 7), 0, (-1), (-1), (-1)]
  rhs := ![0, 0, (4 / 3), 0, 0, 0, 0]
  weight := ![(3 / 16), (3 / 16), (13 / 16), (3 / 16), (1 / 2), (1 / 4), (3 / 16)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (81 / 80)
  high := (73 / 72)

theorem outerHigh09_verified : outerHigh09.Verified (6551 / 6720) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh09_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh09.Feasible β x) : outerHigh09.value x ≤ (6551 / 6720) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh09_verified h)

theorem outerHigh09_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((81 / 80) : ℝ) ≤ β) (hhi : β ≤ ((73 / 72) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh09.value x ≤ ((6551 / 6720) : ℝ) := by
  have raw0 := p.mono (show (9 : Fin 13) ≤ 10 by decide)
  have row0 : (-1) * x 9 + 1 * x 10 ≤ 0 := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.mono (show (10 : Fin 13) ≤ 11 by decide)
  have row1 : (-1) * x 10 + 1 * x 11 ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.endpoint 12 2 7 (by decide)
  have row2 : 1 * x 12 + (9 / 7) * β ≤ (4 / 3) := by
    have hb : max (((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - (2 : ℝ) * β) / (7 : ℝ))
        ≤ ((4 / 3) : ℝ) - ((9 / 7) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw2.trans hb]
  have raw3 := p.mono (show (11 : Fin 13) ≤ 12 by decide)
  have row3 : (-1) * x 11 + 1 * x 12 ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  have raw4 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row4 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw4 ⊢
    linarith only [raw4]
  have raw5 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row5 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw5 ⊢
    linarith only [raw5]
  have raw6 := p.window [8, 8, 8, 8, 9] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row6 : 4 * x 8 + 1 * x 9 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw6 ⊢
    linarith only [raw6]
  apply outerHigh09_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh09] using hlo
  · simpa [outerHigh09] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh09, Fin.sum_univ_succ] <;> linarith! only [row6]

end JSP000299.Certificates
