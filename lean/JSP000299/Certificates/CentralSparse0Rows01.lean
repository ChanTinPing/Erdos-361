import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows01 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨36+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 36 + ((((-1 : ℚ)) : ℝ) * p 37 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1147)/288 : ℝ) ((287)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 37 + ((((-1 : ℚ)) : ℝ) * p 38 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((191)/48 : ℝ) ((1147)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 38 + ((((-1 : ℚ)) : ℝ) * p 39 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((1145)/288 : ℝ) ((191)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 39 + ((((-1 : ℚ)) : ℝ) * p 40 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((143)/36 : ℝ) ((1145)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 40 + ((((-1 : ℚ)) : ℝ) * p 41 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((127)/32 : ℝ) ((143)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 41 + ((((-1 : ℚ)) : ℝ) * p 42 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((571)/144 : ℝ) ((127)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 246 + ((((1 : ℚ)) : ℝ) * p 247 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((937)/288 : ℝ) ≤ ((469)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 247 + ((((1 : ℚ)) : ℝ) * p 248 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((13)/4 : ℝ) ≤ ((937)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 248 + ((((1 : ℚ)) : ℝ) * p 249 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((935)/288 : ℝ) ≤ ((13)/4 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 249 + ((((1 : ℚ)) : ℝ) * p 250 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((467)/144 : ℝ) ≤ ((935)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 250 + ((((1 : ℚ)) : ℝ) * p 251 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((311)/96 : ℝ) ≤ ((467)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 251 + ((((1 : ℚ)) : ℝ) * p 252 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((233)/72 : ℝ) ≤ ((311)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 252 + ((((1 : ℚ)) : ℝ) * p 253 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((931)/288 : ℝ) ≤ ((233)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 253 + ((((1 : ℚ)) : ℝ) * p 254 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((155)/48 : ℝ) ≤ ((931)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 254 + ((((1 : ℚ)) : ℝ) * p 255 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((929)/288 : ℝ) ≤ ((155)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 255 + ((((1 : ℚ)) : ℝ) * p 256 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/9 : ℝ) ≤ ((929)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 256 + ((((1 : ℚ)) : ℝ) * p 257 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((103)/32 : ℝ) ≤ ((29)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 257 + ((((1 : ℚ)) : ℝ) * p 258 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((463)/144 : ℝ) ≤ ((103)/32 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 258 + ((((1 : ℚ)) : ℝ) * p 259 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((925)/288 : ℝ) ≤ ((463)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 259 + ((((1 : ℚ)) : ℝ) * p 260 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((77)/24 : ℝ) ≤ ((925)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 260 + ((((1 : ℚ)) : ℝ) * p 261 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((923)/288 : ℝ) ≤ ((77)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 261 + ((((1 : ℚ)) : ℝ) * p 262 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((461)/144 : ℝ) ≤ ((923)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 262 + ((((1 : ℚ)) : ℝ) * p 263 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((307)/96 : ℝ) ≤ ((461)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 263 + ((((1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((115)/36 : ℝ) ≤ ((307)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 264 + ((((1 : ℚ)) : ℝ) * p 265 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((919)/288 : ℝ) ≤ ((115)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 265 + ((((1 : ℚ)) : ℝ) * p 266 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((51)/16 : ℝ) ≤ ((919)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 266 + ((((1 : ℚ)) : ℝ) * p 267 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((917)/288 : ℝ) ≤ ((51)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 267 + ((((1 : ℚ)) : ℝ) * p 268 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((229)/72 : ℝ) ≤ ((917)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 268 + ((((1 : ℚ)) : ℝ) * p 269 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((305)/96 : ℝ) ≤ ((229)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 269 + ((((1 : ℚ)) : ℝ) * p 270 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((457)/144 : ℝ) ≤ ((305)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 271 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((913)/288 : ℝ)) (t := ((457)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 271 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((19)/6 : ℝ)) (t := ((913)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 272 + ((((-1 : ℚ)) : ℝ) * p 273 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((911)/288 : ℝ)) (t := ((19)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 273 + ((((-1 : ℚ)) : ℝ) * p 274 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((455)/144 : ℝ)) (t := ((911)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 274 + ((((-1 : ℚ)) : ℝ) * p 275 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((101)/32 : ℝ)) (t := ((455)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 275 + ((((-1 : ℚ)) : ℝ) * p 276 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 2 (by decide) (by decide) (s := ((227)/72 : ℝ)) (t := ((101)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
