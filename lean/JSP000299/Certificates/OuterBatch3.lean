import JSP000299.Certificates.OuterRules

open scoped BigOperators Matrix

namespace JSP000299.Certificates

/-- Authentic rational dual from outer 37/84 chamber High #10.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh10 : AffineDual 7 13 where
  coeff := ![![0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![0, 0, 0, (23 / 8), (-1), (-1), (-1)]
  rhs := ![0, 0, 0, (53 / 18), 0, 0, 0]
  weight := ![(3 / 13), (3 / 13), (3 / 13), 1, (5 / 13), (4 / 13), (3 / 13)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (73 / 72)
  high := (731 / 720)

theorem outerHigh10_verified : outerHigh10.Verified (7229 / 7488) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh10_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh10.Feasible β x) : outerHigh10.value x ≤ (7229 / 7488) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh10_verified h)

theorem outerHigh10_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((73 / 72) : ℝ) ≤ β) (hhi : β ≤ ((731 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh10.value x ≤ ((7229 / 7488) : ℝ) := by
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
  have raw3 := p.endpoint 12 1 8 (by decide)
  have row3 : 1 * x 12 + (23 / 8) * β ≤ (53 / 18) := by
    have hb : max (((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ))
        ≤ ((53 / 18) : ℝ) - ((23 / 8) : ℝ) * β := by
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
  apply outerHigh10_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh10] using hlo
  · simpa [outerHigh10] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh10, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #11.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh11 : AffineDual 7 13 where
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
  low := (731 / 720)
  high := (61 / 60)

theorem outerHigh11_verified : outerHigh11.Verified (2183 / 2240) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh11_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh11.Feasible β x) : outerHigh11.value x ≤ (2183 / 2240) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh11_verified h)

theorem outerHigh11_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((731 / 720) : ℝ) ≤ β) (hhi : β ≤ ((61 / 60) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh11.value x ≤ ((2183 / 2240) : ℝ) := by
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
  apply outerHigh11_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh11] using hlo
  · simpa [outerHigh11] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row3]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row4]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row5]
  · norm_num [outerHigh11, Fin.sum_univ_succ] <;> linarith! only [row6]

/-- Authentic rational dual from outer 37/84 chamber High #12.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh12 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![(9 / 8), (-1), (-1), (-1)]
  rhs := ![(7 / 6), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 10), (3 / 10)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (61 / 60)
  high := (733 / 720)

theorem outerHigh12_verified : outerHigh12.Verified (2251 / 2400) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh12_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh12.Feasible β x) : outerHigh12.value x ≤ (2251 / 2400) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh12_verified h)

theorem outerHigh12_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((61 / 60) : ℝ) ≤ β) (hhi : β ≤ ((733 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh12.value x ≤ ((2251 / 2400) : ℝ) := by
  have raw0 := p.endpoint 12 1 8 (by decide)
  have row0 : 1 * x 12 + (9 / 8) * β ≤ (7 / 6) := by
    have hb : max (((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ))
        ≤ ((7 / 6) : ℝ) - ((9 / 8) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh12_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh12] using hlo
  · simpa [outerHigh12] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh12, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh12, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh12, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh12, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #13.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh13 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![(9 / 8), (-1), (-1), (-1)]
  rhs := ![(7 / 6), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 10), (3 / 10)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (733 / 720)
  high := (367 / 360)

theorem outerHigh13_verified : outerHigh13.Verified (9001 / 9600) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh13_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh13.Feasible β x) : outerHigh13.value x ≤ (9001 / 9600) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh13_verified h)

theorem outerHigh13_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((733 / 720) : ℝ) ≤ β) (hhi : β ≤ ((367 / 360) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh13.value x ≤ ((9001 / 9600) : ℝ) := by
  have raw0 := p.endpoint 12 1 8 (by decide)
  have row0 : 1 * x 12 + (9 / 8) * β ≤ (7 / 6) := by
    have hb : max (((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((1 : ℕ) : ℝ) * β) / ((8 : ℕ) : ℝ))
        ≤ ((7 / 6) : ℝ) - ((9 / 8) : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh13_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh13] using hlo
  · simpa [outerHigh13] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh13, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh13, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh13, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh13, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #14.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh14 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]]
  betaCoeff := ![1, (-1), (-1), (-1)]
  rhs := ![(28 / 27), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 10), (3 / 10)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (367 / 360)
  high := (49 / 48)

theorem outerHigh14_verified : outerHigh14.Verified (10099 / 10800) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh14_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh14.Feasible β x) : outerHigh14.value x ≤ (10099 / 10800) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh14_verified h)

theorem outerHigh14_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((367 / 360) : ℝ) ≤ β) (hhi : β ≤ ((49 / 48) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh14.value x ≤ ((10099 / 10800) : ℝ) := by
  have raw0 := p.endpoint 12 0 9 (by decide)
  have row0 : 1 * x 12 + 1 * β ≤ (28 / 27) := by
    have hb : max (((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ))
        ≤ ((28 / 27) : ℝ) - (1 : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [0, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 1 * x 0 + 3 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh14_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh14] using hlo
  · simpa [outerHigh14] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh14, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh14, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh14, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh14, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #15.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh15 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]]
  betaCoeff := ![1, (-1), (-1), (-1)]
  rhs := ![(28 / 27), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 4), (3 / 20)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (49 / 48)
  high := (46 / 45)

theorem outerHigh15_verified : outerHigh15.Verified (4039 / 4320) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh15_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh15.Feasible β x) : outerHigh15.value x ≤ (4039 / 4320) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh15_verified h)

theorem outerHigh15_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((49 / 48) : ℝ) ≤ β) (hhi : β ≤ ((46 / 45) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh15.value x ≤ ((4039 / 4320) : ℝ) := by
  have raw0 := p.endpoint 12 0 9 (by decide)
  have row0 : 1 * x 12 + 1 * β ≤ (28 / 27) := by
    have hb : max (((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ))
        ≤ ((28 / 27) : ℝ) - (1 : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [8, 8, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 5 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh15_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh15] using hlo
  · simpa [outerHigh15] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh15, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh15, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh15, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh15, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #16.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh16 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]]
  betaCoeff := ![1, (-1), (-1), (-1)]
  rhs := ![(28 / 27), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 4), (3 / 20)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (46 / 45)
  high := (737 / 720)

theorem outerHigh16_verified : outerHigh16.Verified (631 / 675) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh16_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh16.Feasible β x) : outerHigh16.value x ≤ (631 / 675) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh16_verified h)

theorem outerHigh16_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((46 / 45) : ℝ) ≤ β) (hhi : β ≤ ((737 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh16.value x ≤ ((631 / 675) : ℝ) := by
  have raw0 := p.endpoint 12 0 9 (by decide)
  have row0 : 1 * x 12 + 1 * β ≤ (28 / 27) := by
    have hb : max (((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ))
        ≤ ((28 / 27) : ℝ) - (1 : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [8, 8, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 5 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh16_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh16] using hlo
  · simpa [outerHigh16] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh16, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh16, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh16, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh16, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #17.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh17 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]]
  betaCoeff := ![1, (-1), (-1), (-1)]
  rhs := ![(28 / 27), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 4), (3 / 20)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (737 / 720)
  high := (41 / 40)

theorem outerHigh17_verified : outerHigh17.Verified (20189 / 21600) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh17_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh17.Feasible β x) : outerHigh17.value x ≤ (20189 / 21600) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh17_verified h)

theorem outerHigh17_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((737 / 720) : ℝ) ≤ β) (hhi : β ≤ ((41 / 40) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh17.value x ≤ ((20189 / 21600) : ℝ) := by
  have raw0 := p.endpoint 12 0 9 (by decide)
  have row0 : 1 * x 12 + 1 * β ≤ (28 / 27) := by
    have hb : max (((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ) - β)
        (threshold β (12 : Fin 13) - ((28 : ℝ) / 3 - ((0 : ℕ) : ℝ) * β) / ((9 : ℕ) : ℝ))
        ≤ ((28 / 27) : ℝ) - (1 : ℝ) * β := by
      apply max_le
      · norm_num [threshold] <;> linarith only [hlo, hhi]
      · norm_num [threshold] <;> linarith only [hlo, hhi]
    linarith only [raw0.trans hb]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [8, 8, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 5 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh17_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh17] using hlo
  · simpa [outerHigh17] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh17, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh17, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh17, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh17, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #18.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh18 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]]
  betaCoeff := ![4, (-1), (-1), (-1)]
  rhs := ![(37 / 9), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 4), (3 / 20)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (41 / 40)
  high := (739 / 720)

theorem outerHigh18_verified : outerHigh18.Verified (3361 / 3600) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh18_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh18.Feasible β x) : outerHigh18.value x ≤ (3361 / 3600) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh18_verified h)

theorem outerHigh18_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((41 / 40) : ℝ) ≤ β) (hhi : β ≤ ((739 / 720) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh18.value x ≤ ((3361 / 3600) : ℝ) := by
  have raw0 := p.spanCap 12
  have row0 : 1 * x 12 + 4 * β ≤ (37 / 9) := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [8, 8, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 5 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh18_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh18] using hlo
  · simpa [outerHigh18] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh18, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh18, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh18, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh18, Fin.sum_univ_succ] <;> linarith! only [row3]

/-- Authentic rational dual from outer 37/84 chamber High #19.
Source revision: 232091287a47827b28747c07ba7c34d9f96d921a; see the deterministic exporter for provenance. -/
def outerHigh19 : AffineDual 4 13 where
  coeff := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
            ![1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
            ![2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0]]
  betaCoeff := ![4, (-1), (-1), (-1)]
  rhs := ![(37 / 9), 0, 0, 0]
  weight := ![1, (1 / 2), (1 / 4), (3 / 20)]
  objective := ![1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  low := (739 / 720)
  high := (37 / 36)

theorem outerHigh19_verified : outerHigh19.Verified (6691 / 7200) := by
  decide +kernel

/-- Arithmetic consequence of the real feasibility hypotheses for this window.
This does not assert those hypotheses for Apéry sets; that is a separate layer. -/
theorem outerHigh19_upper {β : ℝ} {x : Fin 13 → ℝ}
    (h : outerHigh19.Feasible β x) : outerHigh19.value x ≤ (6691 / 7200) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
    (AffineDual.sound outerHigh19_verified h)

theorem outerHigh19_profileBound {β : ℝ} {x : Fin 13 → ℝ}
    (hlo : ((739 / 720) : ℝ) ≤ β) (hhi : β ≤ ((37 / 36) : ℝ))
    (p : QuarterWindowProfile β x) : outerHigh19.value x ≤ ((6691 / 7200) : ℝ) := by
  have raw0 := p.spanCap 12
  have row0 : 1 * x 12 + 4 * β ≤ (37 / 9) := by
    norm_num [threshold] at raw0 ⊢
    linarith only [raw0]
  have raw1 := p.window [0, 4, 4] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row1 : 1 * x 0 + 2 * x 4 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw1 ⊢
    linarith only [raw1]
  have raw2 := p.window [0, 0, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row2 : 2 * x 0 + 1 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw2 ⊢
    linarith only [raw2]
  have raw3 := p.window [8, 8, 8, 8, 8] (by decide) (by
    norm_num [threshold] <;> linarith only [hlo, hhi])
  have row3 : 5 * x 8 + (-1) * β ≤ 0 := by
    norm_num [threshold] at raw3 ⊢
    linarith only [raw3]
  apply outerHigh19_upper
  refine ⟨?_, ?_, p.nonneg, p.periodCap, ?_⟩
  · simpa [outerHigh19] using hlo
  · simpa [outerHigh19] using hhi
  intro j
  fin_cases j
  · norm_num [outerHigh19, Fin.sum_univ_succ] <;> linarith! only [row0]
  · norm_num [outerHigh19, Fin.sum_univ_succ] <;> linarith! only [row1]
  · norm_num [outerHigh19, Fin.sum_univ_succ] <;> linarith! only [row2]
  · norm_num [outerHigh19, Fin.sum_univ_succ] <;> linarith! only [row3]

end JSP000299.Certificates
