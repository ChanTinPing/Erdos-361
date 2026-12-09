import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows08 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨288+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((-1 : ℚ)) : ℝ) * p 852 + ((((1 : ℚ)) : ℝ) * p 853 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((331)/288 : ℝ) ≤ ((83)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 853 + ((((1 : ℚ)) : ℝ) * p 854 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((55)/48 : ℝ) ≤ ((331)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 854 + ((((1 : ℚ)) : ℝ) * p 855 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((329)/288 : ℝ) ≤ ((55)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 855 + ((((1 : ℚ)) : ℝ) * p 856 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((41)/36 : ℝ) ≤ ((329)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 856 + ((((1 : ℚ)) : ℝ) * p 857 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((109)/96 : ℝ) ≤ ((41)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 857 + ((((1 : ℚ)) : ℝ) * p 858 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((163)/144 : ℝ) ≤ ((109)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 858 + ((((1 : ℚ)) : ℝ) * p 859 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((325)/288 : ℝ) ≤ ((163)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 859 + ((((1 : ℚ)) : ℝ) * p 860 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((9)/8 : ℝ) ≤ ((325)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 860 + ((((1 : ℚ)) : ℝ) * p 861 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((323)/288 : ℝ) ≤ ((9)/8 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 861 + ((((1 : ℚ)) : ℝ) * p 862 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((161)/144 : ℝ) ≤ ((323)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 862 + ((((1 : ℚ)) : ℝ) * p 863 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((107)/96 : ℝ) ≤ ((161)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 863 + ((((1 : ℚ)) : ℝ) * p 864 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((10)/9 : ℝ) ≤ ((107)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 864 + ((((1 : ℚ)) : ℝ) * p 865 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((319)/288 : ℝ) ≤ ((10)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 865 + ((((1 : ℚ)) : ℝ) * p 866 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((53)/48 : ℝ) ≤ ((319)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 866 + ((((1 : ℚ)) : ℝ) * p 867 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((317)/288 : ℝ) ≤ ((53)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 867 + ((((1 : ℚ)) : ℝ) * p 868 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((79)/72 : ℝ) ≤ ((317)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 868 + ((((1 : ℚ)) : ℝ) * p 869 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((35)/32 : ℝ) ≤ ((79)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 869 + ((((1 : ℚ)) : ℝ) * p 870 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((157)/144 : ℝ) ≤ ((35)/32 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 870 + ((((1 : ℚ)) : ℝ) * p 871 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((313)/288 : ℝ) ≤ ((157)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 871 + ((((1 : ℚ)) : ℝ) * p 872 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((13)/12 : ℝ) ≤ ((313)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 872 + ((((1 : ℚ)) : ℝ) * p 873 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((311)/288 : ℝ) ≤ ((13)/12 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 873 + ((((1 : ℚ)) : ℝ) * p 874 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((155)/144 : ℝ) ≤ ((311)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 874 + ((((1 : ℚ)) : ℝ) * p 875 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((103)/96 : ℝ) ≤ ((155)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 875 + ((((1 : ℚ)) : ℝ) * p 876 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((77)/72 : ℝ) ≤ ((103)/96 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 876 + ((((-1 : ℚ)) : ℝ) * p 877 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((307)/288 : ℝ) ((77)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 877 + ((((-1 : ℚ)) : ℝ) * p 878 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((17)/16 : ℝ) ((307)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 878 + ((((-1 : ℚ)) : ℝ) * p 879 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((305)/288 : ℝ) ((17)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 879 + ((((-1 : ℚ)) : ℝ) * p 880 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((19)/18 : ℝ) ((305)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 880 + ((((-1 : ℚ)) : ℝ) * p 881 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((101)/96 : ℝ) ((19)/18 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 881 + ((((-1 : ℚ)) : ℝ) * p 882 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((151)/144 : ℝ) ((101)/96 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 882 + ((((-1 : ℚ)) : ℝ) * p 883 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((301)/288 : ℝ) ((151)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 883 + ((((-1 : ℚ)) : ℝ) * p 884 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((25)/24 : ℝ) ((301)/288 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 884 + ((((-1 : ℚ)) : ℝ) * p 885 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((299)/288 : ℝ) ((25)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 911 + ((((-1 : ℚ)) : ℝ) * p 912 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((17)/18 : ℝ) ((91)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 912 + ((((-1 : ℚ)) : ℝ) * p 913 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((271)/288 : ℝ) ((17)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 913 + (0) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((15)/16 : ℝ) ((271)/288 : ℝ) (by norm_num)
    have hz914 := h.belowMin_lo ((15)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp, hz914]

end JSP000299.Certificates.CentralSparse0
