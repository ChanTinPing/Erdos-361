import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_42 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+42,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+42,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+42,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((-1 : ℚ)) : ℝ) * p 62 + ((((1 : ℚ)) : ℝ) * p 63 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((529)/144 : ℝ) ≤ ((265)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 63 + ((((1 : ℚ)) : ℝ) * p 64 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((11)/3 : ℝ) ≤ ((529)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 64 + ((((1 : ℚ)) : ℝ) * p 65 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((527)/144 : ℝ) ≤ ((11)/3 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 65 + ((((1 : ℚ)) : ℝ) * p 66 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((263)/72 : ℝ) ≤ ((527)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 66 + ((((1 : ℚ)) : ℝ) * p 67 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((175)/48 : ℝ) ≤ ((263)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 67 + ((((1 : ℚ)) : ℝ) * p 68 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((131)/36 : ℝ) ≤ ((175)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 68 + ((((1 : ℚ)) : ℝ) * p 69 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((523)/144 : ℝ) ≤ ((131)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 69 + ((((1 : ℚ)) : ℝ) * p 70 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/8 : ℝ) ≤ ((523)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 70 + ((((-1 : ℚ)) : ℝ) * p 71 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((521)/144 : ℝ)) (t := ((29)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 71 + ((((-1 : ℚ)) : ℝ) * p 72 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((65)/18 : ℝ)) (t := ((521)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 72 + ((((-1 : ℚ)) : ℝ) * p 73 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((173)/48 : ℝ)) (t := ((65)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 73 + ((((-1 : ℚ)) : ℝ) * p 74 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((259)/72 : ℝ)) (t := ((173)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 74 + ((((-1 : ℚ)) : ℝ) * p 75 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((517)/144 : ℝ)) (t := ((259)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 75 + ((((-1 : ℚ)) : ℝ) * p 76 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((43)/12 : ℝ)) (t := ((517)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 76 + ((((-1 : ℚ)) : ℝ) * p 77 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((515)/144 : ℝ)) (t := ((43)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 77 + ((((-1 : ℚ)) : ℝ) * p 78 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((257)/72 : ℝ)) (t := ((515)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 78 + ((((-1 : ℚ)) : ℝ) * p 79 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((57)/16 : ℝ)) (t := ((257)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 79 + ((((-1 : ℚ)) : ℝ) * p 80 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((32)/9 : ℝ)) (t := ((57)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 80 + ((((-1 : ℚ)) : ℝ) * p 81 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((511)/144 : ℝ)) (t := ((32)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 81 + ((((-1 : ℚ)) : ℝ) * p 82 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 1 (by decide) (by decide) (s := ((85)/24 : ℝ)) (t := ((511)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 82 + ((((-1 : ℚ)) : ℝ) * p 83 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 2 0 1 (by decide) (by decide) (s := ((509)/144 : ℝ)) (t := ((85)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 83 + ((((-1 : ℚ)) : ℝ) * p 84 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 2 0 1 (by decide) (by decide) (s := ((127)/36 : ℝ)) (t := ((509)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 84 + ((((-1 : ℚ)) : ℝ) * p 85 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((169)/48 : ℝ)) (t := ((127)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 85 + ((((-1 : ℚ)) : ℝ) * p 86 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((253)/72 : ℝ)) (t := ((169)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 86 + ((((-1 : ℚ)) : ℝ) * p 87 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((505)/144 : ℝ)) (t := ((253)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 87 + ((((-1 : ℚ)) : ℝ) * p 88 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((7)/2 : ℝ)) (t := ((505)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 88 + ((((-1 : ℚ)) : ℝ) * p 89 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((503)/144 : ℝ)) (t := ((7)/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 89 + ((((-1 : ℚ)) : ℝ) * p 90 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((251)/72 : ℝ)) (t := ((503)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 90 + ((((-1 : ℚ)) : ℝ) * p 91 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((167)/48 : ℝ)) (t := ((251)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 91 + ((((-1 : ℚ)) : ℝ) * p 92 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((125)/36 : ℝ)) (t := ((167)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 92 + ((((-1 : ℚ)) : ℝ) * p 93 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((499)/144 : ℝ)) (t := ((125)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 93 + ((((-1 : ℚ)) : ℝ) * p 94 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((83)/24 : ℝ)) (t := ((499)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 94 + ((((-1 : ℚ)) : ℝ) * p 95 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((497)/144 : ℝ)) (t := ((83)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 95 + ((((-1 : ℚ)) : ℝ) * p 96 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 1 (by decide) (by decide) (s := ((31)/9 : ℝ)) (t := ((497)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 96 + ((((-1 : ℚ)) : ℝ) * p 97 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 1 1 1 (by decide) (by decide) (s := ((55)/16 : ℝ)) (t := ((31)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 97 + ((((-1 : ℚ)) : ℝ) * p 98 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 1 1 1 (by decide) (by decide) (s := ((247)/72 : ℝ)) (t := ((55)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 98 + ((((-1 : ℚ)) : ℝ) * p 99 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((493)/144 : ℝ)) (t := ((247)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 99 + ((((-1 : ℚ)) : ℝ) * p 100 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((41)/12 : ℝ)) (t := ((493)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 100 + ((((-1 : ℚ)) : ℝ) * p 101 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((491)/144 : ℝ)) (t := ((41)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 101 + ((((-1 : ℚ)) : ℝ) * p 102 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((245)/72 : ℝ)) (t := ((491)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 102 + ((((-1 : ℚ)) : ℝ) * p 103 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((163)/48 : ℝ)) (t := ((245)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 103 + ((((-1 : ℚ)) : ℝ) * p 104 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 1 (by decide) (by decide) (s := ((61)/18 : ℝ)) (t := ((163)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
