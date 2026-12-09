import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_294 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 38) :
    let j : Fin 332 := ⟨i.val+294,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+294,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+294,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((-1 : ℚ)) : ℝ) * p 407 + ((((1 : ℚ)) : ℝ) * p 408 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((23)/18 : ℝ) ≤ ((185)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 408 + ((((1 : ℚ)) : ℝ) * p 409 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((61)/48 : ℝ) ≤ ((23)/18 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 409 + ((((1 : ℚ)) : ℝ) * p 410 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((91)/72 : ℝ) ≤ ((61)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 410 + ((((1 : ℚ)) : ℝ) * p 411 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((181)/144 : ℝ) ≤ ((91)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 411 + ((((1 : ℚ)) : ℝ) * p 412 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((5)/4 : ℝ) ≤ ((181)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 412 + ((((1 : ℚ)) : ℝ) * p 413 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((179)/144 : ℝ) ≤ ((5)/4 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 413 + ((((1 : ℚ)) : ℝ) * p 414 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((89)/72 : ℝ) ≤ ((179)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 414 + ((((1 : ℚ)) : ℝ) * p 415 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((59)/48 : ℝ) ≤ ((89)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 415 + ((((1 : ℚ)) : ℝ) * p 416 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((11)/9 : ℝ) ≤ ((59)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 416 + ((((1 : ℚ)) : ℝ) * p 417 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((175)/144 : ℝ) ≤ ((11)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 417 + ((((1 : ℚ)) : ℝ) * p 418 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((29)/24 : ℝ) ≤ ((175)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 418 + ((((1 : ℚ)) : ℝ) * p 419 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((173)/144 : ℝ) ≤ ((29)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 419 + ((((1 : ℚ)) : ℝ) * p 420 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((43)/36 : ℝ) ≤ ((173)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 420 + ((((1 : ℚ)) : ℝ) * p 421 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((19)/16 : ℝ) ≤ ((43)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 421 + ((((1 : ℚ)) : ℝ) * p 422 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((85)/72 : ℝ) ≤ ((19)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 428 + ((((-1 : ℚ)) : ℝ) * p 429 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((163)/144 : ℝ) ((41)/36 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 429 + ((((-1 : ℚ)) : ℝ) * p 430 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((9)/8 : ℝ) ((163)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 430 + ((((-1 : ℚ)) : ℝ) * p 431 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((161)/144 : ℝ) ((9)/8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 431 + ((((-1 : ℚ)) : ℝ) * p 432 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((10)/9 : ℝ) ((161)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 432 + ((((-1 : ℚ)) : ℝ) * p 433 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((53)/48 : ℝ) ((10)/9 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 433 + ((((-1 : ℚ)) : ℝ) * p 434 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((79)/72 : ℝ) ((53)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 434 + ((((-1 : ℚ)) : ℝ) * p 435 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((157)/144 : ℝ) ((79)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 435 + ((((-1 : ℚ)) : ℝ) * p 436 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((13)/12 : ℝ) ((157)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 436 + ((((-1 : ℚ)) : ℝ) * p 437 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((155)/144 : ℝ) ((13)/12 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 437 + ((((-1 : ℚ)) : ℝ) * p 438 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((77)/72 : ℝ) ((155)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 438 + ((((-1 : ℚ)) : ℝ) * p 439 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((17)/16 : ℝ) ((77)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 439 + ((((-1 : ℚ)) : ℝ) * p 440 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((19)/18 : ℝ) ((17)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 440 + ((((-1 : ℚ)) : ℝ) * p 441 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((151)/144 : ℝ) ((19)/18 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 441 + ((((-1 : ℚ)) : ℝ) * p 442 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((25)/24 : ℝ) ((151)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 442 + ((((-1 : ℚ)) : ℝ) * p 443 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.beforeTop_box ((149)/144 : ℝ) ((25)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 294 + ((((1 : ℚ)) : ℝ) * p 324 + ((((1 : ℚ)) : ℝ) * p 405 + ((((1 : ℚ)) : ℝ) * p 443 + (0)))) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.growth 1 (t := ((149)/144 : ℝ)) (u := ((187)/144 : ℝ)) (L := ((67)/36 : ℝ)) (U := ((149)/72 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 38 + ((((1 : ℚ)) : ℝ) * p 40 + ((((-2 : ℚ)) : ℝ) * p 70 + (0))) ≤ ((((2)/9 : ℚ)) : ℝ)
    have hyp := sP.reflect 2 0 (lo := ((29)/8 : ℝ)) (hi := ((277)/72 : ℝ)) (u := ((29)/8 : ℝ)) (v := ((23)/6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 0 + ((((1 : ℚ)) : ℝ) * p 4 + ((((-1 : ℚ)) : ℝ) * p 134 + ((((-1 : ℚ)) : ℝ) * p 138 + ((((1 : ℚ)) : ℝ) * p 294 + ((((-1 : ℚ)) : ℝ) * p 428 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
    have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((49)/12 : ℝ), ((149)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 56 + ((((1 : ℚ)) : ℝ) * p 114 + ((((1 : ℚ)) : ℝ) * p 128 + ((((-1 : ℚ)) : ℝ) * p 190 + ((((-1 : ℚ)) : ℝ) * p 248 + ((((-1 : ℚ)) : ℝ) * p 262 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
    have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((67)/18 : ℝ), ((239)/72 : ℝ), ((29)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 122 + ((((1 : ℚ)) : ℝ) * p 192 + ((((-1 : ℚ)) : ℝ) * p 256 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 326 + ((((-2 : ℚ)) : ℝ) * p 422 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
    have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((235)/72 : ℝ), ((25)/9 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 60 + ((((1 : ℚ)) : ℝ) * p 100 + ((((1 : ℚ)) : ℝ) * p 138 + ((((-1 : ℚ)) : ℝ) * p 194 + ((((-1 : ℚ)) : ℝ) * p 234 + ((((-1 : ℚ)) : ℝ) * p 272 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
    have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((133)/36 : ℝ), ((41)/12 : ℝ), ((227)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 56 + ((((1 : ℚ)) : ℝ) * p 60 + ((((1 : ℚ)) : ℝ) * p 326 + ((((-1 : ℚ)) : ℝ) * p 328 + (0)))) ≤ (((0 : ℚ)) : ℝ)
    have hL : ((67)/36 : ℝ) ≤ ((2 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 2 0
      norm_num at ha ⊢
      exact ha
    have hR : ((2 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/8 : ℝ) := by
      have ha := h.modulus_hi 2 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_mono h.mono (h.trueModulus 2 0 (by decide)) hL hR (show ((133)/36 : ℝ) ≤ ((67)/18 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 124 + ((((1 : ℚ)) : ℝ) * p 190 + ((((-1 : ℚ)) : ℝ) * p 258 + ((((2 : ℚ)) : ℝ) * p 288 + ((((-1 : ℚ)) : ℝ) * p 324 + ((((-2 : ℚ)) : ℝ) * p 422 + (0)))))) ≤ ((((15)/16 : ℚ)) : ℝ)
    have hL : ((67)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((15)/16 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((13)/4 : ℝ), ((67)/24 : ℝ), ((19)/9 : ℝ), ((19)/9 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
