import JSP000299.Certificates.CentralSparse0Inputs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace JSP000299.Certificates.CentralSparse0

theorem rows02 (F : ℝ→ℝ) (sP : PhysicalProfile F) (j : Fin 36) :
    physicalRow F ⟨72+j.val, by have := j.isLt; omega⟩ := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  let h := sP.base
  fin_cases j
  · change (((-1 : ℚ)) : ℝ) * p 276 + ((((1 : ℚ)) : ℝ) * p 277 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((907)/288 : ℝ) ≤ ((227)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 277 + ((((1 : ℚ)) : ℝ) * p 278 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((151)/48 : ℝ) ≤ ((907)/288 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 298 + ((((-1 : ℚ)) : ℝ) * p 299 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((295)/96 : ℝ) ((443)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 299 + ((((-1 : ℚ)) : ℝ) * p 300 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((221)/72 : ℝ) ((295)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 300 + ((((-1 : ℚ)) : ℝ) * p 301 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((883)/288 : ℝ) ((221)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 301 + ((((-1 : ℚ)) : ℝ) * p 302 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((49)/16 : ℝ) ((883)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 302 + ((((-1 : ℚ)) : ℝ) * p 303 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((881)/288 : ℝ) ((49)/16 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 303 + ((((-1 : ℚ)) : ℝ) * p 304 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((55)/18 : ℝ) ((881)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 304 + ((((-1 : ℚ)) : ℝ) * p 305 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((293)/96 : ℝ) ((55)/18 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 305 + ((((-1 : ℚ)) : ℝ) * p 306 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((439)/144 : ℝ) ((293)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 306 + ((((-1 : ℚ)) : ℝ) * p 307 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((877)/288 : ℝ) ((439)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 307 + ((((-1 : ℚ)) : ℝ) * p 308 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((73)/24 : ℝ) ((877)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 308 + ((((-1 : ℚ)) : ℝ) * p 309 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((875)/288 : ℝ) ((73)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 309 + ((((-1 : ℚ)) : ℝ) * p 310 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((437)/144 : ℝ) ((875)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 310 + ((((-1 : ℚ)) : ℝ) * p 311 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((97)/32 : ℝ) ((437)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 311 + ((((-1 : ℚ)) : ℝ) * p 312 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((109)/36 : ℝ) ((97)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 314 + ((((-1 : ℚ)) : ℝ) * p 315 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((869)/288 : ℝ) ((145)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 315 + ((((-1 : ℚ)) : ℝ) * p 316 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((217)/72 : ℝ) ((869)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 316 + ((((-1 : ℚ)) : ℝ) * p 317 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((289)/96 : ℝ) ((217)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 317 + ((((-1 : ℚ)) : ℝ) * p 318 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((433)/144 : ℝ) ((289)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 318 + ((((-1 : ℚ)) : ℝ) * p 319 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((865)/288 : ℝ) ((433)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 319 + ((((-1 : ℚ)) : ℝ) * p 320 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit (3 : ℝ) ((865)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 320 + ((((-1 : ℚ)) : ℝ) * p 321 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((863)/288 : ℝ) (3 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 321 + ((((-1 : ℚ)) : ℝ) * p 322 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((431)/144 : ℝ) ((863)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 322 + ((((-1 : ℚ)) : ℝ) * p 323 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((287)/96 : ℝ) ((431)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 323 + ((((-1 : ℚ)) : ℝ) * p 324 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((215)/72 : ℝ) ((287)/96 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 324 + ((((-1 : ℚ)) : ℝ) * p 325 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((859)/288 : ℝ) ((215)/72 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 325 + ((((-1 : ℚ)) : ℝ) * p 326 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((143)/48 : ℝ) ((859)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 326 + ((((-1 : ℚ)) : ℝ) * p 327 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((857)/288 : ℝ) ((143)/48 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 327 + ((((-1 : ℚ)) : ℝ) * p 328 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((107)/36 : ℝ) ((857)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 328 + ((((-1 : ℚ)) : ℝ) * p 329 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((95)/32 : ℝ) ((107)/36 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 329 + ((((-1 : ℚ)) : ℝ) * p 330 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((427)/144 : ℝ) ((95)/32 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 330 + ((((-1 : ℚ)) : ℝ) * p 331 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((853)/288 : ℝ) ((427)/144 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 331 + ((((-1 : ℚ)) : ℝ) * p 332 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((71)/24 : ℝ) ((853)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 332 + ((((-1 : ℚ)) : ℝ) * p 333 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((851)/288 : ℝ) ((71)/24 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((1 : ℚ)) : ℝ) * p 333 + ((((-1 : ℚ)) : ℝ) * p 334 + (0)) ≤ ((((1)/288 : ℚ)) : ℝ)
    have hyp := h.unit ((425)/144 : ℝ) ((851)/288 : ℝ) (by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparse0
