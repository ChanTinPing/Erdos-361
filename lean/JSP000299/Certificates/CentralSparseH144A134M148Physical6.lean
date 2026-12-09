import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_252 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+252,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+252,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+252,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((1 : ℚ)) : ℝ) * p 366 + ((((-1 : ℚ)) : ℝ) * p 367 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((25)/16 : ℝ)) (t := ((113)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 367 + ((((-1 : ℚ)) : ℝ) * p 368 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 3 1 1 (by decide) (by decide) (s := ((14)/9 : ℝ)) (t := ((25)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 368 + ((((-1 : ℚ)) : ℝ) * p 369 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((223)/144 : ℝ)) (t := ((14)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 369 + ((((-1 : ℚ)) : ℝ) * p 370 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((37)/24 : ℝ)) (t := ((223)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 370 + ((((-1 : ℚ)) : ℝ) * p 371 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((221)/144 : ℝ)) (t := ((37)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 371 + ((((-1 : ℚ)) : ℝ) * p 372 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((55)/36 : ℝ)) (t := ((221)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 372 + ((((-1 : ℚ)) : ℝ) * p 373 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((73)/48 : ℝ)) (t := ((55)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 373 + ((((-1 : ℚ)) : ℝ) * p 374 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((109)/72 : ℝ)) (t := ((73)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 374 + ((((-1 : ℚ)) : ℝ) * p 375 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((217)/144 : ℝ)) (t := ((109)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 375 + ((((-1 : ℚ)) : ℝ) * p 376 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((3)/2 : ℝ)) (t := ((217)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 376 + ((((-1 : ℚ)) : ℝ) * p 377 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 0 3 (by decide) (by decide) (s := ((215)/144 : ℝ)) (t := ((3)/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 377 + ((((-1 : ℚ)) : ℝ) * p 378 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 3 2 1 (by decide) (by decide) (s := ((107)/72 : ℝ)) (t := ((215)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 378 + ((((-1 : ℚ)) : ℝ) * p 379 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((71)/48 : ℝ)) (t := ((107)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 379 + ((((-1 : ℚ)) : ℝ) * p 380 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((53)/36 : ℝ)) (t := ((71)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 380 + ((((-1 : ℚ)) : ℝ) * p 381 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((211)/144 : ℝ)) (t := ((53)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 381 + ((((-1 : ℚ)) : ℝ) * p 382 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 1 3 (by decide) (by decide) (s := ((35)/24 : ℝ)) (t := ((211)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 382 + ((((-1 : ℚ)) : ℝ) * p 383 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((209)/144 : ℝ)) (t := ((35)/24 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 383 + ((((-1 : ℚ)) : ℝ) * p 384 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((13)/9 : ℝ)) (t := ((209)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 384 + ((((-1 : ℚ)) : ℝ) * p 385 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((23)/16 : ℝ)) (t := ((13)/9 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 385 + ((((-1 : ℚ)) : ℝ) * p 386 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 2 3 (by decide) (by decide) (s := ((103)/72 : ℝ)) (t := ((23)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 386 + ((((-1 : ℚ)) : ℝ) * p 387 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((205)/144 : ℝ)) (t := ((103)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 387 + ((((-1 : ℚ)) : ℝ) * p 388 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((17)/12 : ℝ)) (t := ((205)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 388 + ((((-1 : ℚ)) : ℝ) * p 389 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((203)/144 : ℝ)) (t := ((17)/12 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 389 + ((((-1 : ℚ)) : ℝ) * p 390 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((101)/72 : ℝ)) (t := ((203)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 390 + ((((-1 : ℚ)) : ℝ) * p 391 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((67)/48 : ℝ)) (t := ((101)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 391 + ((((-1 : ℚ)) : ℝ) * p 392 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 2 3 1 (by decide) (by decide) (s := ((25)/18 : ℝ)) (t := ((67)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 392 + ((((-1 : ℚ)) : ℝ) * p 393 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 1 3 1 (by decide) (by decide) (s := ((199)/144 : ℝ)) (t := ((25)/18 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 393 + ((((-1 : ℚ)) : ℝ) * p 394 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 4 1 3 1 (by decide) (by decide) (s := ((11)/8 : ℝ)) (t := ((199)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 394 + ((((-1 : ℚ)) : ℝ) * p 395 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 4 (by decide) (by decide) (s := ((197)/144 : ℝ)) (t := ((11)/8 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 395 + ((((-1 : ℚ)) : ℝ) * p 396 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 4 (by decide) (by decide) (s := ((49)/36 : ℝ)) (t := ((197)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 396 + ((((-1 : ℚ)) : ℝ) * p 397 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 0 4 (by decide) (by decide) (s := ((65)/48 : ℝ)) (t := ((49)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 397 + ((((-1 : ℚ)) : ℝ) * p 398 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((97)/72 : ℝ)) (t := ((65)/48 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 398 + ((((-1 : ℚ)) : ℝ) * p 399 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 4 (by decide) (by decide) (s := ((193)/144 : ℝ)) (t := ((97)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 399 + ((((-1 : ℚ)) : ℝ) * p 400 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 4 (by decide) (by decide) (s := ((4)/3 : ℝ)) (t := ((193)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 400 + ((((-1 : ℚ)) : ℝ) * p 401 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 0 1 4 (by decide) (by decide) (s := ((191)/144 : ℝ)) (t := ((4)/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 401 + ((((-1 : ℚ)) : ℝ) * p 402 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((95)/72 : ℝ)) (t := ((191)/144 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 402 + ((((-1 : ℚ)) : ℝ) * p 403 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((21)/16 : ℝ)) (t := ((95)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 403 + ((((-1 : ℚ)) : ℝ) * p 404 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((47)/36 : ℝ)) (t := ((21)/16 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 404 + ((((-1 : ℚ)) : ℝ) * p 405 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.gap 3 1 4 1 (by decide) (by decide) (s := ((187)/144 : ℝ)) (t := ((47)/36 : ℝ)) (by norm_num) (by norm_num) (by norm_num [sparseGapBound,sparseBoxWidth,max_def]) (by norm_num [sparseGapBound,sparseBoxWidth,max_def])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 405 + ((((1 : ℚ)) : ℝ) * p 406 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((31)/24 : ℝ) ≤ ((187)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 405 + (0) ≤ ((((281)/2970 : ℚ)) : ℝ)
    have hyp := sP.small ((187)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 406 + ((((1 : ℚ)) : ℝ) * p 407 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((185)/144 : ℝ) ≤ ((31)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
