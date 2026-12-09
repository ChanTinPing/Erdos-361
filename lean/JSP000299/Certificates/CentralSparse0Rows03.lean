import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows03 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨108+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 334 + ((((-1 : ℚ)) : ℝ) * p 335 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((283)/96 : ℝ) ((425)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 335 + ((((-1 : ℚ)) : ℝ) * p 336 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((53)/18 : ℝ) ((283)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 336 + ((((-1 : ℚ)) : ℝ) * p 337 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((847)/288 : ℝ) ((53)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 337 + ((((-1 : ℚ)) : ℝ) * p 338 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((47)/16 : ℝ) ((847)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 338 + ((((-1 : ℚ)) : ℝ) * p 339 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((845)/288 : ℝ) ((47)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 339 + ((((-1 : ℚ)) : ℝ) * p 340 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((211)/72 : ℝ) ((845)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 340 + ((((-1 : ℚ)) : ℝ) * p 341 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((281)/96 : ℝ) ((211)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 341 + ((((-1 : ℚ)) : ℝ) * p 342 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((421)/144 : ℝ) ((281)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 342 + ((((-1 : ℚ)) : ℝ) * p 343 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((841)/288 : ℝ) ((421)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 343 + ((((-1 : ℚ)) : ℝ) * p 344 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((35)/12 : ℝ) ((841)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 344 + ((((-1 : ℚ)) : ℝ) * p 345 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((839)/288 : ℝ) ((35)/12 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 345 + ((((-1 : ℚ)) : ℝ) * p 346 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((419)/144 : ℝ) ((839)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 346 + ((((-1 : ℚ)) : ℝ) * p 347 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((93)/32 : ℝ) ((419)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 347 + ((((-1 : ℚ)) : ℝ) * p 348 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((209)/72 : ℝ) ((93)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 348 + ((((-1 : ℚ)) : ℝ) * p 349 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((835)/288 : ℝ) ((209)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 349 + ((((-1 : ℚ)) : ℝ) * p 350 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((139)/48 : ℝ) ((835)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 350 + ((((-1 : ℚ)) : ℝ) * p 351 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((833)/288 : ℝ) ((139)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 351 + ((((-1 : ℚ)) : ℝ) * p 352 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((26)/9 : ℝ) ((833)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 352 + ((((-1 : ℚ)) : ℝ) * p 353 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((277)/96 : ℝ) ((26)/9 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 353 + ((((-1 : ℚ)) : ℝ) * p 354 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((415)/144 : ℝ) ((277)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 354 + ((((-1 : ℚ)) : ℝ) * p 355 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((829)/288 : ℝ) ((415)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 355 + ((((-1 : ℚ)) : ℝ) * p 356 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((23)/8 : ℝ) ((829)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 356 + ((((-1 : ℚ)) : ℝ) * p 357 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((827)/288 : ℝ) ((23)/8 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 357 + ((((-1 : ℚ)) : ℝ) * p 358 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((413)/144 : ℝ) ((827)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 358 + ((((-1 : ℚ)) : ℝ) * p 359 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((275)/96 : ℝ) ((413)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 359 + ((((-1 : ℚ)) : ℝ) * p 360 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((103)/36 : ℝ) ((275)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 360 + ((((-1 : ℚ)) : ℝ) * p 361 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((823)/288 : ℝ) ((103)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 361 + ((((-1 : ℚ)) : ℝ) * p 362 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((137)/48 : ℝ) ((823)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 362 + ((((-1 : ℚ)) : ℝ) * p 363 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((821)/288 : ℝ) ((137)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 363 + ((((-1 : ℚ)) : ℝ) * p 364 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((205)/72 : ℝ) ((821)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 364 + ((((-1 : ℚ)) : ℝ) * p 365 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((91)/32 : ℝ) ((205)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 365 + ((((-1 : ℚ)) : ℝ) * p 366 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((409)/144 : ℝ) ((91)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 366 + ((((-1 : ℚ)) : ℝ) * p 367 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((817)/288 : ℝ) ((409)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 367 + ((((-1 : ℚ)) : ℝ) * p 368 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((17)/6 : ℝ) ((817)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 368 + ((((-1 : ℚ)) : ℝ) * p 369 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((815)/288 : ℝ) ((17)/6 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 369 + ((((-1 : ℚ)) : ℝ) * p 370 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((407)/144 : ℝ) ((815)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
