import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows09 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 7) :
    physicalRow F ⟨324+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((-1 : ℚ)) : ℝ) * p 586 + ((((1 : ℚ)) : ℝ) * p 644 + ((((1 : ℚ)) : ℝ) * p 813 + ((((1 : ℚ)) : ℝ) * p 885 + (0)))) ≤ (((0 : ℚ)) : ℝ)
    have hyp := sP.growth
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 42 + ((((2 : ℚ)) : ℝ) * p 276 + ((((-1 : ℚ)) : ℝ) * p 312 + ((((-2 : ℚ)) : ℝ) * p 546 + (0)))) ≤ ((((271)/288 : ℚ)) : ℝ)
    have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((271)/288 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((571)/144 : ℝ), ((227)/72 : ℝ), ((227)/72 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 16 + ((((-1 : ℚ)) : ℝ) * p 314 + ((((3 : ℚ)) : ℝ) * p 578 + ((((-3 : ℚ)) : ℝ) * p 876 + (0)))) ≤ ((((299)/288 : ℚ)) : ℝ)
    have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 0 1
      norm_num at ha ⊢
      exact ha
    have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((299)/288 : ℝ) := by
      have ha := h.modulus_hi 0 1
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((73)/18 : ℝ), ((101)/48 : ℝ), ((101)/48 : ℝ), ((101)/48 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 246 + ((((1 : ℚ)) : ℝ) * p 376 + ((((-1 : ℚ)) : ℝ) * p 516 + ((((2 : ℚ)) : ℝ) * p 578 + ((((-1 : ℚ)) : ℝ) * p 646 + ((((-2 : ℚ)) : ℝ) * p 848 + (0)))))) ≤ ((((271)/288 : ℚ)) : ℝ)
    have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((271)/288 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((469)/144 : ℝ), ((101)/36 : ℝ), ((101)/48 : ℝ), ((101)/48 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 0 + ((((1 : ℚ)) : ℝ) * p 8 + ((((-1 : ℚ)) : ℝ) * p 270 + ((((-1 : ℚ)) : ℝ) * p 278 + ((((1 : ℚ)) : ℝ) * p 586 + ((((-1 : ℚ)) : ℝ) * p 856 + (0)))))) ≤ ((((271)/288 : ℚ)) : ℝ)
    have hL : ((15)/16 : ℝ) ≤ ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 1 0
      norm_num at ha ⊢
      exact ha
    have hR : ((1 : ℕ) : ℝ)*h.a + ((0 : ℕ) : ℝ)*h.m ≤ ((271)/288 : ℝ) := by
      have ha := h.modulus_hi 1 0
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 1 0 (by decide)) hL hR [((37)/9 : ℝ), ((49)/12 : ℝ), ((299)/144 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 0 + ((((-1 : ℚ)) : ℝ) * p 298 + ((((2 : ℚ)) : ℝ) * p 312 + ((((-2 : ℚ)) : ℝ) * p 610 + (0)))) ≤ ((((299)/288 : ℚ)) : ℝ)
    have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 0 1
      norm_num at ha ⊢
      exact ha
    have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((299)/288 : ℝ) := by
      have ha := h.modulus_hi 0 1
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((37)/9 : ℝ), ((109)/36 : ℝ), ((109)/36 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((2 : ℚ)) : ℝ) * p 312 + ((((-2 : ℚ)) : ℝ) * p 610 + ((((2 : ℚ)) : ℝ) * p 613 + ((((-2 : ℚ)) : ℝ) * p 911 + (0)))) ≤ ((((299)/288 : ℚ)) : ℝ)
    have hL : ((149)/144 : ℝ) ≤ ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m := by
      have ha := h.modulus_lo 0 1
      norm_num at ha ⊢
      exact ha
    have hR : ((0 : ℕ) : ℝ)*h.a + ((1 : ℕ) : ℝ)*h.m ≤ ((299)/288 : ℝ) := by
      have ha := h.modulus_hi 0 1
      norm_num at ha ⊢
      exact ha
    have hyp := uncertainModulus_window h.mono (h.trueModulus 0 1 (by decide)) hL hR [((109)/36 : ℝ), ((109)/36 : ℝ), ((571)/288 : ℝ), ((571)/288 : ℝ)] (by norm_num [List.forall_mem_cons]) (by norm_num [List.sum_cons])
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
