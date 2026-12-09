import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows07 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨252+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((-1 : ℚ)) : ℝ) * p 816 + ((((1 : ℚ)) : ℝ) * p 817 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((367)/288 : ℝ) ≤ ((23)/18 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 817 + ((((1 : ℚ)) : ℝ) * p 818 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((61)/48 : ℝ) ≤ ((367)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 818 + ((((1 : ℚ)) : ℝ) * p 819 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((365)/288 : ℝ) ≤ ((61)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 819 + ((((1 : ℚ)) : ℝ) * p 820 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((91)/72 : ℝ) ≤ ((365)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 820 + ((((1 : ℚ)) : ℝ) * p 821 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((121)/96 : ℝ) ≤ ((91)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 821 + ((((1 : ℚ)) : ℝ) * p 822 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((181)/144 : ℝ) ≤ ((121)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 822 + ((((1 : ℚ)) : ℝ) * p 823 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((361)/288 : ℝ) ≤ ((181)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 823 + ((((1 : ℚ)) : ℝ) * p 824 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((5)/4 : ℝ) ≤ ((361)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 824 + ((((1 : ℚ)) : ℝ) * p 825 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((359)/288 : ℝ) ≤ ((5)/4 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 825 + ((((1 : ℚ)) : ℝ) * p 826 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((179)/144 : ℝ) ≤ ((359)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 826 + ((((1 : ℚ)) : ℝ) * p 827 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((119)/96 : ℝ) ≤ ((179)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 827 + ((((1 : ℚ)) : ℝ) * p 828 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((89)/72 : ℝ) ≤ ((119)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 828 + ((((1 : ℚ)) : ℝ) * p 829 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((355)/288 : ℝ) ≤ ((89)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 829 + ((((1 : ℚ)) : ℝ) * p 830 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((59)/48 : ℝ) ≤ ((355)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 830 + ((((1 : ℚ)) : ℝ) * p 831 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((353)/288 : ℝ) ≤ ((59)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 831 + ((((1 : ℚ)) : ℝ) * p 832 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((11)/9 : ℝ) ≤ ((353)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 832 + ((((1 : ℚ)) : ℝ) * p 833 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((39)/32 : ℝ) ≤ ((11)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 833 + ((((1 : ℚ)) : ℝ) * p 834 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((175)/144 : ℝ) ≤ ((39)/32 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 834 + ((((1 : ℚ)) : ℝ) * p 835 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((349)/288 : ℝ) ≤ ((175)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 835 + ((((1 : ℚ)) : ℝ) * p 836 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/24 : ℝ) ≤ ((349)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 836 + ((((1 : ℚ)) : ℝ) * p 837 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((347)/288 : ℝ) ≤ ((29)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 837 + ((((1 : ℚ)) : ℝ) * p 838 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((173)/144 : ℝ) ≤ ((347)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 838 + ((((1 : ℚ)) : ℝ) * p 839 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((115)/96 : ℝ) ≤ ((173)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 839 + ((((1 : ℚ)) : ℝ) * p 840 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((43)/36 : ℝ) ≤ ((115)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 840 + ((((1 : ℚ)) : ℝ) * p 841 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((343)/288 : ℝ) ≤ ((43)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 841 + ((((1 : ℚ)) : ℝ) * p 842 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((19)/16 : ℝ) ≤ ((343)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 842 + ((((1 : ℚ)) : ℝ) * p 843 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((341)/288 : ℝ) ≤ ((19)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 843 + ((((1 : ℚ)) : ℝ) * p 844 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((85)/72 : ℝ) ≤ ((341)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 844 + ((((1 : ℚ)) : ℝ) * p 845 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((113)/96 : ℝ) ≤ ((85)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 845 + ((((1 : ℚ)) : ℝ) * p 846 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((169)/144 : ℝ) ≤ ((113)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 846 + ((((1 : ℚ)) : ℝ) * p 847 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((337)/288 : ℝ) ≤ ((169)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 847 + ((((1 : ℚ)) : ℝ) * p 848 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((7)/6 : ℝ) ≤ ((337)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 848 + ((((1 : ℚ)) : ℝ) * p 849 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((335)/288 : ℝ) ≤ ((7)/6 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 849 + ((((1 : ℚ)) : ℝ) * p 850 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((167)/144 : ℝ) ≤ ((335)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 850 + ((((1 : ℚ)) : ℝ) * p 851 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((37)/32 : ℝ) ≤ ((167)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 851 + ((((1 : ℚ)) : ℝ) * p 852 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((83)/72 : ℝ) ≤ ((37)/32 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
