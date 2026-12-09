import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_0 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+0,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+0,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+0,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 1 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((197)/48 : ℝ) ((37)/9 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 1 + ((((-1 : ℚ)) : ℝ) * p 2 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((295)/72 : ℝ) ((197)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 2 + ((((-1 : ℚ)) : ℝ) * p 3 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((589)/144 : ℝ) ((295)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 4 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((49)/12 : ℝ) ((589)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 5 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((587)/144 : ℝ) ((49)/12 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 5 + ((((-1 : ℚ)) : ℝ) * p 6 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((293)/72 : ℝ) ((587)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 6 + ((((-1 : ℚ)) : ℝ) * p 7 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((65)/16 : ℝ) ((293)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 7 + ((((-1 : ℚ)) : ℝ) * p 8 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((73)/18 : ℝ) ((65)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 9 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((583)/144 : ℝ) ((73)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 9 + ((((-1 : ℚ)) : ℝ) * p 10 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((97)/24 : ℝ) ((583)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 10 + ((((-1 : ℚ)) : ℝ) * p 11 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((581)/144 : ℝ) ((97)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 11 + ((((-1 : ℚ)) : ℝ) * p 12 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((145)/36 : ℝ) ((581)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 12 + ((((-1 : ℚ)) : ℝ) * p 13 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((193)/48 : ℝ) ((145)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 13 + ((((-1 : ℚ)) : ℝ) * p 14 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((289)/72 : ℝ) ((193)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 14 + ((((-1 : ℚ)) : ℝ) * p 15 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((577)/144 : ℝ) ((289)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 15 + ((((-1 : ℚ)) : ℝ) * p 16 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit (4 : ℝ) ((577)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 16 + ((((-1 : ℚ)) : ℝ) * p 17 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((575)/144 : ℝ) (4 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 17 + ((((-1 : ℚ)) : ℝ) * p 18 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((287)/72 : ℝ) ((575)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 18 + ((((-1 : ℚ)) : ℝ) * p 19 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((191)/48 : ℝ) ((287)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 19 + ((((-1 : ℚ)) : ℝ) * p 20 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((143)/36 : ℝ) ((191)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 20 + ((((-1 : ℚ)) : ℝ) * p 21 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((571)/144 : ℝ) ((143)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 21 + ((((-1 : ℚ)) : ℝ) * p 22 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((95)/24 : ℝ) ((571)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 22 + ((((-1 : ℚ)) : ℝ) * p 23 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((569)/144 : ℝ) ((95)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 23 + ((((-1 : ℚ)) : ℝ) * p 24 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((71)/18 : ℝ) ((569)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 24 + ((((-1 : ℚ)) : ℝ) * p 25 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((63)/16 : ℝ) ((71)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 25 + ((((-1 : ℚ)) : ℝ) * p 26 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((283)/72 : ℝ) ((63)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 26 + ((((-1 : ℚ)) : ℝ) * p 27 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((565)/144 : ℝ) ((283)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 27 + ((((-1 : ℚ)) : ℝ) * p 28 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((47)/12 : ℝ) ((565)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 28 + ((((-1 : ℚ)) : ℝ) * p 29 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((563)/144 : ℝ) ((47)/12 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 29 + ((((-1 : ℚ)) : ℝ) * p 30 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((281)/72 : ℝ) ((563)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 30 + ((((-1 : ℚ)) : ℝ) * p 31 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((187)/48 : ℝ) ((281)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 31 + ((((-1 : ℚ)) : ℝ) * p 32 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((35)/9 : ℝ) ((187)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 32 + ((((-1 : ℚ)) : ℝ) * p 33 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((559)/144 : ℝ) ((35)/9 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 33 + ((((-1 : ℚ)) : ℝ) * p 34 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((31)/8 : ℝ) ((559)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 34 + ((((-1 : ℚ)) : ℝ) * p 35 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((557)/144 : ℝ) ((31)/8 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 35 + ((((-1 : ℚ)) : ℝ) * p 36 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((139)/36 : ℝ) ((557)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 36 + ((((-1 : ℚ)) : ℝ) * p 37 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((185)/48 : ℝ) ((139)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 37 + ((((-1 : ℚ)) : ℝ) * p 38 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((277)/72 : ℝ) ((185)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 38 + ((((-1 : ℚ)) : ℝ) * p 39 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((553)/144 : ℝ) ((277)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 39 + ((((-1 : ℚ)) : ℝ) * p 40 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
    have hyp := h.unit ((23)/6 : ℝ) ((553)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 60 + ((((1 : ℚ)) : ℝ) * p 61 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((59)/16 : ℝ) ≤ ((133)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 61 + ((((1 : ℚ)) : ℝ) * p 62 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((265)/72 : ℝ) ≤ ((59)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
