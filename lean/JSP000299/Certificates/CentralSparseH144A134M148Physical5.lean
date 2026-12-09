import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_210 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+210,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+210,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+210,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((1 : ℚ)) : ℝ) * p 284 + ((((-1 : ℚ)) : ℝ) * p 285 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((307)/144 : ℝ)) (t := ((77)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 285 + ((((-1 : ℚ)) : ℝ) * p 286 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((17)/8 : ℝ)) (t := ((307)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 286 + ((((-1 : ℚ)) : ℝ) * p 287 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((305)/144 : ℝ)) (t := ((17)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 287 + ((((-1 : ℚ)) : ℝ) * p 288 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 3 (by decide) (by decide) (s := ((19)/9 : ℝ)) (t := ((305)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 328 + ((((-1 : ℚ)) : ℝ) * p 329 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((263)/144 : ℝ)) (t := ((11)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 329 + ((((-1 : ℚ)) : ℝ) * p 330 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((131)/72 : ℝ)) (t := ((263)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 330 + ((((-1 : ℚ)) : ℝ) * p 331 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((29)/16 : ℝ)) (t := ((131)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 331 + ((((-1 : ℚ)) : ℝ) * p 332 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 3 (by decide) (by decide) (s := ((65)/36 : ℝ)) (t := ((29)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 332 + ((((-1 : ℚ)) : ℝ) * p 333 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 0 2 (by decide) (by decide) (s := ((259)/144 : ℝ)) (t := ((65)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 333 + ((((-1 : ℚ)) : ℝ) * p 334 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((43)/24 : ℝ)) (t := ((259)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 334 + ((((-1 : ℚ)) : ℝ) * p 335 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((257)/144 : ℝ)) (t := ((43)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 335 + ((((-1 : ℚ)) : ℝ) * p 336 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((16)/9 : ℝ)) (t := ((257)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 336 + ((((-1 : ℚ)) : ℝ) * p 337 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 3 (by decide) (by decide) (s := ((85)/48 : ℝ)) (t := ((16)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 337 + ((((-1 : ℚ)) : ℝ) * p 338 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 2 0 2 (by decide) (by decide) (s := ((127)/72 : ℝ)) (t := ((85)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 338 + ((((-1 : ℚ)) : ℝ) * p 339 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((253)/144 : ℝ)) (t := ((127)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 339 + ((((-1 : ℚ)) : ℝ) * p 340 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((7)/4 : ℝ)) (t := ((253)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 340 + ((((-1 : ℚ)) : ℝ) * p 341 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((251)/144 : ℝ)) (t := ((7)/4 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 341 + ((((-1 : ℚ)) : ℝ) * p 342 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((125)/72 : ℝ)) (t := ((251)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 342 + ((((-1 : ℚ)) : ℝ) * p 343 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((83)/48 : ℝ)) (t := ((125)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 343 + ((((-1 : ℚ)) : ℝ) * p 344 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 1 2 (by decide) (by decide) (s := ((31)/18 : ℝ)) (t := ((83)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 344 + ((((-1 : ℚ)) : ℝ) * p 345 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 5 0 1 (by decide) (by decide) (s := ((247)/144 : ℝ)) (t := ((31)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 345 + ((((-1 : ℚ)) : ℝ) * p 346 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((41)/24 : ℝ)) (t := ((247)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 346 + ((((-1 : ℚ)) : ℝ) * p 347 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((245)/144 : ℝ)) (t := ((41)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 347 + ((((-1 : ℚ)) : ℝ) * p 348 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((61)/36 : ℝ)) (t := ((245)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 348 + ((((-1 : ℚ)) : ℝ) * p 349 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((27)/16 : ℝ)) (t := ((61)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 349 + ((((-1 : ℚ)) : ℝ) * p 350 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((121)/72 : ℝ)) (t := ((27)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 350 + ((((-1 : ℚ)) : ℝ) * p 351 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 2 2 (by decide) (by decide) (s := ((241)/144 : ℝ)) (t := ((121)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 351 + ((((-1 : ℚ)) : ℝ) * p 352 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 0 2 2 (by decide) (by decide) (s := ((5)/3 : ℝ)) (t := ((241)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 352 + ((((-1 : ℚ)) : ℝ) * p 353 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((239)/144 : ℝ)) (t := ((5)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 353 + ((((-1 : ℚ)) : ℝ) * p 354 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((119)/72 : ℝ)) (t := ((239)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 354 + ((((-1 : ℚ)) : ℝ) * p 355 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((79)/48 : ℝ)) (t := ((119)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 355 + ((((-1 : ℚ)) : ℝ) * p 356 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((59)/36 : ℝ)) (t := ((79)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 356 + ((((-1 : ℚ)) : ℝ) * p 357 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((235)/144 : ℝ)) (t := ((59)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 357 + ((((-1 : ℚ)) : ℝ) * p 358 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 3 2 (by decide) (by decide) (s := ((13)/8 : ℝ)) (t := ((235)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 358 + ((((-1 : ℚ)) : ℝ) * p 359 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((233)/144 : ℝ)) (t := ((13)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 359 + ((((-1 : ℚ)) : ℝ) * p 360 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((29)/18 : ℝ)) (t := ((233)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 360 + ((((-1 : ℚ)) : ℝ) * p 361 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 4 1 1 (by decide) (by decide) (s := ((77)/48 : ℝ)) (t := ((29)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 361 + ((((-1 : ℚ)) : ℝ) * p 362 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 4 (by decide) (by decide) (s := ((115)/72 : ℝ)) (t := ((77)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 362 + ((((-1 : ℚ)) : ℝ) * p 363 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.gapTwo_box ((229)/144 : ℝ) ((115)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 363 + ((((-1 : ℚ)) : ℝ) * p 364 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 0 4 (by decide) (by decide) (s := ((19)/12 : ℝ)) (t := ((229)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 364 + ((((-1 : ℚ)) : ℝ) * p 365 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((227)/144 : ℝ)) (t := ((19)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 365 + ((((-1 : ℚ)) : ℝ) * p 366 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((113)/72 : ℝ)) (t := ((227)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
