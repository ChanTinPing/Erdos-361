import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows05 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨180+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 546 + ((((-1 : ℚ)) : ℝ) * p 547 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((637)/288 : ℝ)) (t := ((319)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 547 + ((((-1 : ℚ)) : ℝ) * p 548 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((53)/24 : ℝ)) (t := ((637)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 548 + ((((-1 : ℚ)) : ℝ) * p 549 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((635)/288 : ℝ)) (t := ((53)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 549 + ((((-1 : ℚ)) : ℝ) * p 550 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((317)/144 : ℝ)) (t := ((635)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 550 + ((((-1 : ℚ)) : ℝ) * p 551 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((211)/96 : ℝ)) (t := ((317)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 551 + ((((-1 : ℚ)) : ℝ) * p 552 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((79)/36 : ℝ)) (t := ((211)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 552 + ((((-1 : ℚ)) : ℝ) * p 553 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((631)/288 : ℝ)) (t := ((79)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 553 + ((((-1 : ℚ)) : ℝ) * p 554 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((35)/16 : ℝ)) (t := ((631)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 554 + ((((-1 : ℚ)) : ℝ) * p 555 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((629)/288 : ℝ)) (t := ((35)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 555 + ((((-1 : ℚ)) : ℝ) * p 556 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((157)/72 : ℝ)) (t := ((629)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 556 + ((((-1 : ℚ)) : ℝ) * p 557 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((209)/96 : ℝ)) (t := ((157)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 557 + ((((-1 : ℚ)) : ℝ) * p 558 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((209)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 558 + ((((-1 : ℚ)) : ℝ) * p 559 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((625)/288 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 559 + ((((-1 : ℚ)) : ℝ) * p 560 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((13)/6 : ℝ)) (t := ((625)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 560 + ((((-1 : ℚ)) : ℝ) * p 561 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((623)/288 : ℝ)) (t := ((13)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 561 + ((((-1 : ℚ)) : ℝ) * p 562 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((311)/144 : ℝ)) (t := ((623)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 562 + ((((-1 : ℚ)) : ℝ) * p 563 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((69)/32 : ℝ)) (t := ((311)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 563 + ((((-1 : ℚ)) : ℝ) * p 564 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((155)/72 : ℝ)) (t := ((69)/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 564 + ((((-1 : ℚ)) : ℝ) * p 565 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((619)/288 : ℝ)) (t := ((155)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 565 + ((((-1 : ℚ)) : ℝ) * p 566 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((103)/48 : ℝ)) (t := ((619)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 566 + ((((-1 : ℚ)) : ℝ) * p 567 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((617)/288 : ℝ)) (t := ((103)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 567 + ((((-1 : ℚ)) : ℝ) * p 568 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((617)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 568 + ((((-1 : ℚ)) : ℝ) * p 569 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((205)/96 : ℝ)) (t := ((77)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 569 + ((((-1 : ℚ)) : ℝ) * p 570 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((307)/144 : ℝ)) (t := ((205)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 570 + ((((-1 : ℚ)) : ℝ) * p 571 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((613)/288 : ℝ)) (t := ((307)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 571 + ((((-1 : ℚ)) : ℝ) * p 572 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((17)/8 : ℝ)) (t := ((613)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 572 + ((((-1 : ℚ)) : ℝ) * p 573 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((611)/288 : ℝ)) (t := ((17)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 573 + ((((-1 : ℚ)) : ℝ) * p 574 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((305)/144 : ℝ)) (t := ((611)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 574 + ((((-1 : ℚ)) : ℝ) * p 575 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((203)/96 : ℝ)) (t := ((305)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 575 + ((((-1 : ℚ)) : ℝ) * p 576 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((19)/9 : ℝ)) (t := ((203)/96 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 576 + ((((-1 : ℚ)) : ℝ) * p 577 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((607)/288 : ℝ)) (t := ((19)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 577 + ((((-1 : ℚ)) : ℝ) * p 578 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((101)/48 : ℝ)) (t := ((607)/288 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 610 + ((((-1 : ℚ)) : ℝ) * p 611 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((191)/96 : ℝ) ((287)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 611 + ((((-1 : ℚ)) : ℝ) * p 612 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((143)/72 : ℝ) ((191)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 612 + ((((-1 : ℚ)) : ℝ) * p 613 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((571)/288 : ℝ) ((143)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 613 + ((((-1 : ℚ)) : ℝ) * p 614 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((95)/48 : ℝ) ((571)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
