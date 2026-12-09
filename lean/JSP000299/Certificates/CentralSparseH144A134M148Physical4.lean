import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_168 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+168,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+168,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+168,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((-1 : ℚ)) : ℝ) * p 242 + ((((1 : ℚ)) : ℝ) * p 243 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((349)/144 : ℝ) ≤ ((175)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 243 + ((((1 : ℚ)) : ℝ) * p 244 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/12 : ℝ) ≤ ((349)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 244 + ((((1 : ℚ)) : ℝ) * p 245 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((347)/144 : ℝ) ≤ ((29)/12 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 245 + ((((1 : ℚ)) : ℝ) * p 246 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((173)/72 : ℝ) ≤ ((347)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 246 + ((((1 : ℚ)) : ℝ) * p 247 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((115)/48 : ℝ) ≤ ((173)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 247 + ((((1 : ℚ)) : ℝ) * p 248 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((43)/18 : ℝ) ≤ ((115)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 248 + ((((-1 : ℚ)) : ℝ) * p 249 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((343)/144 : ℝ)) (t := ((43)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 249 + ((((-1 : ℚ)) : ℝ) * p 250 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((19)/8 : ℝ)) (t := ((343)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 250 + ((((-1 : ℚ)) : ℝ) * p 251 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((341)/144 : ℝ)) (t := ((19)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 251 + ((((-1 : ℚ)) : ℝ) * p 252 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((85)/36 : ℝ)) (t := ((341)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 252 + ((((-1 : ℚ)) : ℝ) * p 253 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((113)/48 : ℝ)) (t := ((85)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 253 + ((((-1 : ℚ)) : ℝ) * p 254 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((169)/72 : ℝ)) (t := ((113)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 254 + ((((-1 : ℚ)) : ℝ) * p 255 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((337)/144 : ℝ)) (t := ((169)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 255 + ((((-1 : ℚ)) : ℝ) * p 256 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((7)/3 : ℝ)) (t := ((337)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 256 + ((((-1 : ℚ)) : ℝ) * p 257 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((335)/144 : ℝ)) (t := ((7)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 257 + ((((-1 : ℚ)) : ℝ) * p 258 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 3 1 (by decide) (by decide) (s := ((167)/72 : ℝ)) (t := ((335)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 258 + ((((-1 : ℚ)) : ℝ) * p 259 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((37)/16 : ℝ)) (t := ((167)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 259 + ((((-1 : ℚ)) : ℝ) * p 260 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((83)/36 : ℝ)) (t := ((37)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 260 + ((((-1 : ℚ)) : ℝ) * p 261 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 3 1 (by decide) (by decide) (s := ((331)/144 : ℝ)) (t := ((83)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 261 + ((((-1 : ℚ)) : ℝ) * p 262 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((55)/24 : ℝ)) (t := ((331)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 262 + ((((-1 : ℚ)) : ℝ) * p 263 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((329)/144 : ℝ)) (t := ((55)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 263 + ((((-1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((41)/18 : ℝ)) (t := ((329)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 264 + ((((-1 : ℚ)) : ℝ) * p 265 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((109)/48 : ℝ)) (t := ((41)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 265 + ((((-1 : ℚ)) : ℝ) * p 266 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((163)/72 : ℝ)) (t := ((109)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 266 + ((((-1 : ℚ)) : ℝ) * p 267 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((325)/144 : ℝ)) (t := ((163)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 267 + ((((-1 : ℚ)) : ℝ) * p 268 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((9)/4 : ℝ)) (t := ((325)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 268 + ((((-1 : ℚ)) : ℝ) * p 269 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((323)/144 : ℝ)) (t := ((9)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 269 + ((((-1 : ℚ)) : ℝ) * p 270 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((161)/72 : ℝ)) (t := ((323)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 271 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((107)/48 : ℝ)) (t := ((161)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 271 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 4 1 (by decide) (by decide) (s := ((20)/9 : ℝ)) (t := ((107)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 272 + ((((-1 : ℚ)) : ℝ) * p 273 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((319)/144 : ℝ)) (t := ((20)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 273 + ((((-1 : ℚ)) : ℝ) * p 274 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((53)/24 : ℝ)) (t := ((319)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 274 + ((((-1 : ℚ)) : ℝ) * p 275 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((317)/144 : ℝ)) (t := ((53)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 275 + ((((-1 : ℚ)) : ℝ) * p 276 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((79)/36 : ℝ)) (t := ((317)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 276 + ((((-1 : ℚ)) : ℝ) * p 277 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 2 (by decide) (by decide) (s := ((35)/16 : ℝ)) (t := ((79)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 277 + ((((-1 : ℚ)) : ℝ) * p 278 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 1 2 (by decide) (by decide) (s := ((157)/72 : ℝ)) (t := ((35)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 278 + ((((-1 : ℚ)) : ℝ) * p 279 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((313)/144 : ℝ)) (t := ((157)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 279 + ((((-1 : ℚ)) : ℝ) * p 280 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((13)/6 : ℝ)) (t := ((313)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 280 + ((((-1 : ℚ)) : ℝ) * p 281 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((311)/144 : ℝ)) (t := ((13)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 281 + ((((-1 : ℚ)) : ℝ) * p 282 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((155)/72 : ℝ)) (t := ((311)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 282 + ((((-1 : ℚ)) : ℝ) * p 283 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 2 (by decide) (by decide) (s := ((103)/48 : ℝ)) (t := ((155)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 283 + ((((-1 : ℚ)) : ℝ) * p 284 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((77)/36 : ℝ)) (t := ((103)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
