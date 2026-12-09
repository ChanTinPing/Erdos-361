import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows00 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨0+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 1 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1183)/288 : ℝ) ((37)/9 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 1 + ((((-1 : ℚ)) : ℝ) * p 2 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((197)/48 : ℝ) ((1183)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 2 + ((((-1 : ℚ)) : ℝ) * p 3 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1181)/288 : ℝ) ((197)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 4 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((295)/72 : ℝ) ((1181)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 5 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((131)/32 : ℝ) ((295)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 5 + ((((-1 : ℚ)) : ℝ) * p 6 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((589)/144 : ℝ) ((131)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 6 + ((((-1 : ℚ)) : ℝ) * p 7 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1177)/288 : ℝ) ((589)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 7 + ((((-1 : ℚ)) : ℝ) * p 8 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((49)/12 : ℝ) ((1177)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 9 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1175)/288 : ℝ) ((49)/12 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 9 + ((((-1 : ℚ)) : ℝ) * p 10 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((587)/144 : ℝ) ((1175)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 10 + ((((-1 : ℚ)) : ℝ) * p 11 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((391)/96 : ℝ) ((587)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 11 + ((((-1 : ℚ)) : ℝ) * p 12 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((293)/72 : ℝ) ((391)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 12 + ((((-1 : ℚ)) : ℝ) * p 13 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1171)/288 : ℝ) ((293)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 13 + ((((-1 : ℚ)) : ℝ) * p 14 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((65)/16 : ℝ) ((1171)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 14 + ((((-1 : ℚ)) : ℝ) * p 15 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1169)/288 : ℝ) ((65)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 15 + ((((-1 : ℚ)) : ℝ) * p 16 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((73)/18 : ℝ) ((1169)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 16 + ((((-1 : ℚ)) : ℝ) * p 17 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((389)/96 : ℝ) ((73)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 17 + ((((-1 : ℚ)) : ℝ) * p 18 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((583)/144 : ℝ) ((389)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 18 + ((((-1 : ℚ)) : ℝ) * p 19 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1165)/288 : ℝ) ((583)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 19 + ((((-1 : ℚ)) : ℝ) * p 20 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((97)/24 : ℝ) ((1165)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 20 + ((((-1 : ℚ)) : ℝ) * p 21 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1163)/288 : ℝ) ((97)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 21 + ((((-1 : ℚ)) : ℝ) * p 22 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((581)/144 : ℝ) ((1163)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 22 + ((((-1 : ℚ)) : ℝ) * p 23 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((129)/32 : ℝ) ((581)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 23 + ((((-1 : ℚ)) : ℝ) * p 24 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((145)/36 : ℝ) ((129)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 24 + ((((-1 : ℚ)) : ℝ) * p 25 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1159)/288 : ℝ) ((145)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 25 + ((((-1 : ℚ)) : ℝ) * p 26 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((193)/48 : ℝ) ((1159)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 26 + ((((-1 : ℚ)) : ℝ) * p 27 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1157)/288 : ℝ) ((193)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 27 + ((((-1 : ℚ)) : ℝ) * p 28 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((289)/72 : ℝ) ((1157)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 28 + ((((-1 : ℚ)) : ℝ) * p 29 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((385)/96 : ℝ) ((289)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 29 + ((((-1 : ℚ)) : ℝ) * p 30 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((577)/144 : ℝ) ((385)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 30 + ((((-1 : ℚ)) : ℝ) * p 31 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1153)/288 : ℝ) ((577)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 31 + ((((-1 : ℚ)) : ℝ) * p 32 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit (4 : ℝ) ((1153)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 32 + ((((-1 : ℚ)) : ℝ) * p 33 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1151)/288 : ℝ) (4 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 33 + ((((-1 : ℚ)) : ℝ) * p 34 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((575)/144 : ℝ) ((1151)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 34 + ((((-1 : ℚ)) : ℝ) * p 35 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((383)/96 : ℝ) ((575)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 35 + ((((-1 : ℚ)) : ℝ) * p 36 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((287)/72 : ℝ) ((383)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
