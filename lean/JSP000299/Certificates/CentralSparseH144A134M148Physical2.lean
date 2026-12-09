import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_84 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+84,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+84,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+84,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((1 : ℚ)) : ℝ) * p 104 + ((((-1 : ℚ)) : ℝ) * p 105 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((487)/144 : ℝ)) (t := ((61)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 105 + ((((-1 : ℚ)) : ℝ) * p 106 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((27)/8 : ℝ)) (t := ((487)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 106 + ((((-1 : ℚ)) : ℝ) * p 107 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((485)/144 : ℝ)) (t := ((27)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 107 + ((((-1 : ℚ)) : ℝ) * p 108 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((121)/36 : ℝ)) (t := ((485)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 108 + ((((-1 : ℚ)) : ℝ) * p 109 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((161)/48 : ℝ)) (t := ((121)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 109 + ((((-1 : ℚ)) : ℝ) * p 110 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((241)/72 : ℝ)) (t := ((161)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 110 + ((((-1 : ℚ)) : ℝ) * p 111 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 2 1 (by decide) (by decide) (s := ((481)/144 : ℝ)) (t := ((241)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 111 + ((((-1 : ℚ)) : ℝ) * p 112 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 2 1 (by decide) (by decide) (s := ((10)/3 : ℝ)) (t := ((481)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 112 + ((((-1 : ℚ)) : ℝ) * p 113 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((479)/144 : ℝ)) (t := ((10)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 113 + ((((-1 : ℚ)) : ℝ) * p 114 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((239)/72 : ℝ)) (t := ((479)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 114 + ((((-1 : ℚ)) : ℝ) * p 115 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((53)/16 : ℝ)) (t := ((239)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 115 + ((((-1 : ℚ)) : ℝ) * p 116 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((119)/36 : ℝ)) (t := ((53)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 116 + ((((-1 : ℚ)) : ℝ) * p 117 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((475)/144 : ℝ)) (t := ((119)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 117 + ((((-1 : ℚ)) : ℝ) * p 118 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((79)/24 : ℝ)) (t := ((475)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 118 + ((((-1 : ℚ)) : ℝ) * p 119 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((473)/144 : ℝ)) (t := ((79)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 119 + ((((-1 : ℚ)) : ℝ) * p 120 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((59)/18 : ℝ)) (t := ((473)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 120 + ((((-1 : ℚ)) : ℝ) * p 121 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((157)/48 : ℝ)) (t := ((59)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 121 + ((((-1 : ℚ)) : ℝ) * p 122 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((235)/72 : ℝ)) (t := ((157)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 122 + ((((-1 : ℚ)) : ℝ) * p 123 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((469)/144 : ℝ)) (t := ((235)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 123 + ((((-1 : ℚ)) : ℝ) * p 124 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 1 (by decide) (by decide) (s := ((13)/4 : ℝ)) (t := ((469)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 124 + ((((1 : ℚ)) : ℝ) * p 125 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((467)/144 : ℝ) ≤ ((13)/4 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 125 + ((((1 : ℚ)) : ℝ) * p 126 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((233)/72 : ℝ) ≤ ((467)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 126 + ((((1 : ℚ)) : ℝ) * p 127 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((155)/48 : ℝ) ≤ ((233)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 127 + ((((1 : ℚ)) : ℝ) * p 128 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/9 : ℝ) ≤ ((155)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 128 + ((((1 : ℚ)) : ℝ) * p 129 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((463)/144 : ℝ) ≤ ((29)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 129 + ((((1 : ℚ)) : ℝ) * p 130 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((77)/24 : ℝ) ≤ ((463)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 130 + ((((1 : ℚ)) : ℝ) * p 131 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((461)/144 : ℝ) ≤ ((77)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 131 + ((((1 : ℚ)) : ℝ) * p 132 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((115)/36 : ℝ) ≤ ((461)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 132 + ((((1 : ℚ)) : ℝ) * p 133 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((51)/16 : ℝ) ≤ ((115)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 133 + ((((1 : ℚ)) : ℝ) * p 134 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((229)/72 : ℝ) ≤ ((51)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 134 + ((((1 : ℚ)) : ℝ) * p 135 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((457)/144 : ℝ) ≤ ((229)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 135 + ((((1 : ℚ)) : ℝ) * p 136 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((19)/6 : ℝ) ≤ ((457)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 136 + ((((1 : ℚ)) : ℝ) * p 137 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((455)/144 : ℝ) ≤ ((19)/6 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 137 + ((((1 : ℚ)) : ℝ) * p 138 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((227)/72 : ℝ) ≤ ((455)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 192 + ((((1 : ℚ)) : ℝ) * p 193 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((133)/48 : ℝ) ≤ ((25)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 193 + ((((1 : ℚ)) : ℝ) * p 194 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((199)/72 : ℝ) ≤ ((133)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 194 + ((((1 : ℚ)) : ℝ) * p 195 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((397)/144 : ℝ) ≤ ((199)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 195 + ((((1 : ℚ)) : ℝ) * p 196 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((11)/4 : ℝ) ≤ ((397)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 196 + ((((1 : ℚ)) : ℝ) * p 197 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((395)/144 : ℝ) ≤ ((11)/4 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 197 + ((((1 : ℚ)) : ℝ) * p 198 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((197)/72 : ℝ) ≤ ((395)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 198 + ((((1 : ℚ)) : ℝ) * p 199 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((131)/48 : ℝ) ≤ ((197)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 199 + ((((1 : ℚ)) : ℝ) * p 200 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((49)/18 : ℝ) ≤ ((131)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
