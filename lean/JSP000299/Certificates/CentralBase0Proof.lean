import JSP000299.Certificates.CentralBase0
import JSP000299.Certificates.CentralBaseline

set_option linter.unusedSimpArgs false

namespace JSP000299.Certificates.CentralBase0

-- All ragged-grid indices >= 462 are below the true minimum.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem physical (F : ℝ → ℝ) (h : CentralBaseline F ((28)/3 : ℝ) ((37)/9 : ℝ) ((65)/72 : ℝ) ((131)/144 : ℝ) ((37)/36 : ℝ) ((149)/144 : ℝ) ((13)/144 : ℝ)) :
    F ((37)/9 : ℝ) ≤ ((1721)/1728 : ℚ) := by
  let p : ℕ → ℝ := prefixAt F ((37)/9 : ℝ) (144 : ℝ)
  have hn (i : Fin 62) : 0 ≤ p (originalIndex i) := h.nonneg _
  have hc (i : Fin 62) : p (originalIndex i) ≤ (cert.cap : ℝ) := by
    have hh := h.cap (((37)/9 : ℝ) - (↑(originalIndex i) : ℝ)/(144 : ℝ))
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p, prefixAt, cert] using hh
  have hr (j : Fin 62) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    fin_cases j
    · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 1 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((197)/48 : ℝ) ((37)/9 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 1 + ((((-1 : ℚ)) : ℝ) * p 2 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((295)/72 : ℝ) ((197)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 2 + ((((-1 : ℚ)) : ℝ) * p 3 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((589)/144 : ℝ) ((295)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 3 + ((((-1 : ℚ)) : ℝ) * p 4 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((49)/12 : ℝ) ((589)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((-1 : ℚ)) : ℝ) * p 263 + ((((1 : ℚ)) : ℝ) * p 264 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.mono (show ((41)/18 : ℝ) ≤ ((329)/144 : ℝ) by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 390 + ((((-1 : ℚ)) : ℝ) * p 391 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((67)/48 : ℝ) ((101)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 391 + ((((-1 : ℚ)) : ℝ) * p 392 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((25)/18 : ℝ) ((67)/48 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 392 + ((((-1 : ℚ)) : ℝ) * p 393 + (0)) ≤ ((((1)/144 : ℚ)) : ℝ)
      have hyp := h.unit ((199)/144 : ℝ) ((25)/18 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 393 + ((((-1 : ℚ)) : ℝ) * p 394 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((11)/8 : ℝ) ((199)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 394 + ((((-1 : ℚ)) : ℝ) * p 395 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((197)/144 : ℝ) ((11)/8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 395 + ((((-1 : ℚ)) : ℝ) * p 396 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((49)/36 : ℝ) ((197)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 396 + ((((-1 : ℚ)) : ℝ) * p 397 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((65)/48 : ℝ) ((49)/36 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 397 + ((((-1 : ℚ)) : ℝ) * p 398 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((97)/72 : ℝ) ((65)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 398 + ((((-1 : ℚ)) : ℝ) * p 399 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((193)/144 : ℝ) ((97)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 399 + ((((-1 : ℚ)) : ℝ) * p 400 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((4)/3 : ℝ) ((193)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 400 + ((((-1 : ℚ)) : ℝ) * p 401 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((191)/144 : ℝ) ((4)/3 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 401 + ((((-1 : ℚ)) : ℝ) * p 402 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((95)/72 : ℝ) ((191)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 402 + ((((-1 : ℚ)) : ℝ) * p 403 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((21)/16 : ℝ) ((95)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 403 + ((((-1 : ℚ)) : ℝ) * p 404 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((47)/36 : ℝ) ((21)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 404 + ((((-1 : ℚ)) : ℝ) * p 405 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((187)/144 : ℝ) ((47)/36 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 405 + ((((-1 : ℚ)) : ℝ) * p 406 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((31)/24 : ℝ) ((187)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 406 + ((((-1 : ℚ)) : ℝ) * p 407 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((185)/144 : ℝ) ((31)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 407 + ((((-1 : ℚ)) : ℝ) * p 408 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((23)/18 : ℝ) ((185)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 408 + ((((-1 : ℚ)) : ℝ) * p 409 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((61)/48 : ℝ) ((23)/18 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 409 + ((((-1 : ℚ)) : ℝ) * p 410 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((91)/72 : ℝ) ((61)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 410 + ((((-1 : ℚ)) : ℝ) * p 411 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((181)/144 : ℝ) ((91)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 411 + ((((-1 : ℚ)) : ℝ) * p 412 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((5)/4 : ℝ) ((181)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 412 + ((((-1 : ℚ)) : ℝ) * p 413 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((179)/144 : ℝ) ((5)/4 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 413 + ((((-1 : ℚ)) : ℝ) * p 414 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((89)/72 : ℝ) ((179)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 414 + ((((-1 : ℚ)) : ℝ) * p 415 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((59)/48 : ℝ) ((89)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 415 + ((((-1 : ℚ)) : ℝ) * p 416 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((11)/9 : ℝ) ((59)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 416 + ((((-1 : ℚ)) : ℝ) * p 417 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((175)/144 : ℝ) ((11)/9 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 417 + ((((-1 : ℚ)) : ℝ) * p 418 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((29)/24 : ℝ) ((175)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 418 + ((((-1 : ℚ)) : ℝ) * p 419 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((173)/144 : ℝ) ((29)/24 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 419 + ((((-1 : ℚ)) : ℝ) * p 420 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((43)/36 : ℝ) ((173)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 420 + ((((-1 : ℚ)) : ℝ) * p 421 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((19)/16 : ℝ) ((43)/36 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 421 + ((((-1 : ℚ)) : ℝ) * p 422 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((85)/72 : ℝ) ((19)/16 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 422 + ((((-1 : ℚ)) : ℝ) * p 423 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((169)/144 : ℝ) ((85)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 423 + ((((-1 : ℚ)) : ℝ) * p 424 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((7)/6 : ℝ) ((169)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 424 + ((((-1 : ℚ)) : ℝ) * p 425 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((167)/144 : ℝ) ((7)/6 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 425 + ((((-1 : ℚ)) : ℝ) * p 426 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((83)/72 : ℝ) ((167)/144 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 426 + ((((-1 : ℚ)) : ℝ) * p 427 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((55)/48 : ℝ) ((83)/72 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((1 : ℚ)) : ℝ) * p 427 + ((((-1 : ℚ)) : ℝ) * p 428 + (0)) ≤ (((0 : ℚ)) : ℝ)
      have hyp := h.beforeTop_box ((41)/36 : ℝ) ((55)/48 : ℝ) (by norm_num) (by norm_num) (by norm_num)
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
    · change (((-1 : ℚ)) : ℝ) * p 390 + (0) ≤ ((((-13)/144 : ℚ)) : ℝ)
      have hyp := h.early_box ((101)/72 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
    · change (((4 : ℚ)) : ℝ) * p 263 + ((((-4 : ℚ)) : ℝ) * p 393 + ((((1 : ℚ)) : ℝ) * p 443 + (0))) ≤ ((((131)/144 : ℚ)) : ℝ)
      have hL : ((65)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((131)/144 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((329)/144 : ℝ), ((329)/144 : ℝ), ((329)/144 : ℝ), ((329)/144 : ℝ), ((149)/144 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      have hz573 := h.belowMin_lo ((19)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp, hz573]
    · change (((2 : ℚ)) : ℝ) * p 4 + ((((-2 : ℚ)) : ℝ) * p 134 + ((((2 : ℚ)) : ℝ) * p 443 + (0))) ≤ ((((131)/144 : ℚ)) : ℝ)
      have hL : ((65)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((131)/144 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((49)/12 : ℝ), ((49)/12 : ℝ), ((149)/144 : ℝ), ((149)/144 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      have hz573 := h.belowMin_lo ((19)/144 : ℝ) (by norm_num)
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp, hz573]
    · change (((3 : ℚ)) : ℝ) * p 134 + ((((-3 : ℚ)) : ℝ) * p 264 + (0)) ≤ ((((131)/144 : ℚ)) : ℝ)
      have hL : ((65)/72 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
        have ha := h.modulus_lo 1 0
        norm_num at ha ⊢
        exact ha
      have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((131)/144 : ℝ) := by
        have ha := h.modulus_hi 1 0
        norm_num at ha ⊢
        exact ha
      have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((229)/72 : ℝ), ((229)/72 : ℝ), ((229)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
      norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
      all_goals linarith only [hyp]
  simpa only [p, prefixAt, Nat.cast_zero, zero_div, sub_zero] using conditional p hn hc hr

end JSP000299.Certificates.CentralBase0
