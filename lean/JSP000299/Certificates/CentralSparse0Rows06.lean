import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows06 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨216+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((1 : ℚ)) : ℝ) * p 614 + ((((-1 : ℚ)) : ℝ) * p 615 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((569)/288 : ℝ) ((95)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 615 + ((((-1 : ℚ)) : ℝ) * p 616 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((71)/36 : ℝ) ((569)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 616 + ((((-1 : ℚ)) : ℝ) * p 617 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((63)/32 : ℝ) ((71)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 617 + ((((-1 : ℚ)) : ℝ) * p 618 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((283)/144 : ℝ) ((63)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 618 + ((((-1 : ℚ)) : ℝ) * p 619 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((565)/288 : ℝ) ((283)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 619 + ((((-1 : ℚ)) : ℝ) * p 620 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((47)/24 : ℝ) ((565)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 620 + ((((-1 : ℚ)) : ℝ) * p 621 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((563)/288 : ℝ) ((47)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 621 + ((((-1 : ℚ)) : ℝ) * p 622 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((281)/144 : ℝ) ((563)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 622 + ((((-1 : ℚ)) : ℝ) * p 623 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((187)/96 : ℝ) ((281)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 623 + ((((-1 : ℚ)) : ℝ) * p 624 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((35)/18 : ℝ) ((187)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 624 + ((((-1 : ℚ)) : ℝ) * p 625 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((559)/288 : ℝ) ((35)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 625 + ((((-1 : ℚ)) : ℝ) * p 626 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((31)/16 : ℝ) ((559)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 626 + ((((-1 : ℚ)) : ℝ) * p 627 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((557)/288 : ℝ) ((31)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 627 + ((((-1 : ℚ)) : ℝ) * p 628 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((139)/72 : ℝ) ((557)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 628 + ((((-1 : ℚ)) : ℝ) * p 629 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((185)/96 : ℝ) ((139)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 629 + ((((-1 : ℚ)) : ℝ) * p 630 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((277)/144 : ℝ) ((185)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 630 + ((((-1 : ℚ)) : ℝ) * p 631 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((553)/288 : ℝ) ((277)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 631 + ((((-1 : ℚ)) : ℝ) * p 632 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((23)/12 : ℝ) ((553)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 632 + ((((-1 : ℚ)) : ℝ) * p 633 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((551)/288 : ℝ) ((23)/12 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 633 + ((((-1 : ℚ)) : ℝ) * p 634 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((275)/144 : ℝ) ((551)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 634 + ((((-1 : ℚ)) : ℝ) * p 635 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((61)/32 : ℝ) ((275)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 635 + ((((-1 : ℚ)) : ℝ) * p 636 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((137)/72 : ℝ) ((61)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 636 + ((((-1 : ℚ)) : ℝ) * p 637 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((547)/288 : ℝ) ((137)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 637 + ((((-1 : ℚ)) : ℝ) * p 638 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((91)/48 : ℝ) ((547)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 638 + ((((-1 : ℚ)) : ℝ) * p 639 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((545)/288 : ℝ) ((91)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 639 + ((((-1 : ℚ)) : ℝ) * p 640 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((17)/9 : ℝ) ((545)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 640 + ((((-1 : ℚ)) : ℝ) * p 641 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((181)/96 : ℝ) ((17)/9 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 641 + ((((-1 : ℚ)) : ℝ) * p 642 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((271)/144 : ℝ) ((181)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 642 + ((((-1 : ℚ)) : ℝ) * p 643 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((541)/288 : ℝ) ((271)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 643 + ((((-1 : ℚ)) : ℝ) * p 644 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((15)/8 : ℝ) ((541)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 644 + ((((1 : ℚ)) : ℝ) * p 645 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((539)/288 : ℝ) ≤ ((15)/8 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 645 + ((((1 : ℚ)) : ℝ) * p 646 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((269)/144 : ℝ) ≤ ((539)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 813 + ((((1 : ℚ)) : ℝ) * p 814 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((185)/144 : ℝ) ≤ ((371)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 813 + (0) ≤ ((((281)/2970 : ℚ)) : ℝ)
    have hyp := sP.small
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 814 + ((((1 : ℚ)) : ℝ) * p 815 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((41)/32 : ℝ) ≤ ((185)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 815 + ((((1 : ℚ)) : ℝ) * p 816 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((23)/18 : ℝ) ≤ ((41)/32 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
