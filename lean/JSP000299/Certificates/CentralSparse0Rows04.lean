import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows04 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨144+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 370 + ((((-1 : ℚ)) : ℝ) * p 371 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((271)/96 : ℝ) ((407)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 371 + ((((-1 : ℚ)) : ℝ) * p 372 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((203)/72 : ℝ) ((271)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 372 + ((((-1 : ℚ)) : ℝ) * p 373 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((811)/288 : ℝ) ((203)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 373 + ((((-1 : ℚ)) : ℝ) * p 374 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((45)/16 : ℝ) ((811)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 374 + ((((-1 : ℚ)) : ℝ) * p 375 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((809)/288 : ℝ) ((45)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 375 + ((((-1 : ℚ)) : ℝ) * p 376 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((101)/36 : ℝ) ((809)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 516 + ((((-1 : ℚ)) : ℝ) * p 517 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((667)/288 : ℝ)) (t := ((167)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 517 + ((((-1 : ℚ)) : ℝ) * p 518 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((37)/16 : ℝ)) (t := ((667)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 518 + ((((-1 : ℚ)) : ℝ) * p 519 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((665)/288 : ℝ)) (t := ((37)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 519 + ((((-1 : ℚ)) : ℝ) * p 520 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((83)/36 : ℝ)) (t := ((665)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 520 + ((((-1 : ℚ)) : ℝ) * p 521 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((221)/96 : ℝ)) (t := ((83)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 521 + ((((-1 : ℚ)) : ℝ) * p 522 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((331)/144 : ℝ)) (t := ((221)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 522 + ((((-1 : ℚ)) : ℝ) * p 523 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((661)/288 : ℝ)) (t := ((331)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 523 + ((((-1 : ℚ)) : ℝ) * p 524 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((55)/24 : ℝ)) (t := ((661)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 524 + ((((-1 : ℚ)) : ℝ) * p 525 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((659)/288 : ℝ)) (t := ((55)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 525 + ((((-1 : ℚ)) : ℝ) * p 526 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((329)/144 : ℝ)) (t := ((659)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 526 + ((((-1 : ℚ)) : ℝ) * p 527 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((73)/32 : ℝ)) (t := ((329)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 527 + ((((-1 : ℚ)) : ℝ) * p 528 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((41)/18 : ℝ)) (t := ((73)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 528 + ((((-1 : ℚ)) : ℝ) * p 529 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((655)/288 : ℝ)) (t := ((41)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 529 + ((((-1 : ℚ)) : ℝ) * p 530 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((109)/48 : ℝ)) (t := ((655)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 530 + ((((-1 : ℚ)) : ℝ) * p 531 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((653)/288 : ℝ)) (t := ((109)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 531 + ((((-1 : ℚ)) : ℝ) * p 532 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((163)/72 : ℝ)) (t := ((653)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 532 + ((((-1 : ℚ)) : ℝ) * p 533 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((217)/96 : ℝ)) (t := ((163)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 533 + ((((-1 : ℚ)) : ℝ) * p 534 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((325)/144 : ℝ)) (t := ((217)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 534 + ((((-1 : ℚ)) : ℝ) * p 535 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((649)/288 : ℝ)) (t := ((325)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 535 + ((((-1 : ℚ)) : ℝ) * p 536 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((9)/4 : ℝ)) (t := ((649)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 536 + ((((-1 : ℚ)) : ℝ) * p 537 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((647)/288 : ℝ)) (t := ((9)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 537 + ((((-1 : ℚ)) : ℝ) * p 538 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((323)/144 : ℝ)) (t := ((647)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 538 + ((((-1 : ℚ)) : ℝ) * p 539 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((215)/96 : ℝ)) (t := ((323)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 539 + ((((-1 : ℚ)) : ℝ) * p 540 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((161)/72 : ℝ)) (t := ((215)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 540 + ((((-1 : ℚ)) : ℝ) * p 541 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((643)/288 : ℝ)) (t := ((161)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 541 + ((((-1 : ℚ)) : ℝ) * p 542 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((107)/48 : ℝ)) (t := ((643)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 542 + ((((-1 : ℚ)) : ℝ) * p 543 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((641)/288 : ℝ)) (t := ((107)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 543 + ((((-1 : ℚ)) : ℝ) * p 544 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((20)/9 : ℝ)) (t := ((641)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 544 + ((((-1 : ℚ)) : ℝ) * p 545 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((71)/32 : ℝ)) (t := ((20)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 545 + ((((-1 : ℚ)) : ℝ) * p 546 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((319)/144 : ℝ)) (t := ((71)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
