import JSP000299.Certificates.CentralSparseH144A134M148Verified

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical_rows_126 (F : ℝ→ℝ) (sP : CentralSparseBox F (67/72) (15/16) (37/36) (149/144)) (i : Fin 42) :
    let j : Fin 332 := ⟨i.val+126,by have hi:=i.isLt; omega⟩
    let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
    SparseTerms.value (p ∘ originalIndex) (cert.rows j)≤cert.rhs j := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+126,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+126,by have hi := i.isLt; omega⟩
  fin_cases i
  · change (((-1 : ℚ)) : ℝ) * p 200 + ((((1 : ℚ)) : ℝ) * p 201 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((391)/144 : ℝ) ≤ ((49)/18 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 201 + ((((1 : ℚ)) : ℝ) * p 202 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((65)/24 : ℝ) ≤ ((391)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 202 + ((((1 : ℚ)) : ℝ) * p 203 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((389)/144 : ℝ) ≤ ((65)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 203 + ((((1 : ℚ)) : ℝ) * p 204 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((97)/36 : ℝ) ≤ ((389)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 204 + ((((1 : ℚ)) : ℝ) * p 205 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((43)/16 : ℝ) ≤ ((97)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 205 + ((((1 : ℚ)) : ℝ) * p 206 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((193)/72 : ℝ) ≤ ((43)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 206 + ((((1 : ℚ)) : ℝ) * p 207 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((385)/144 : ℝ) ≤ ((193)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 207 + ((((1 : ℚ)) : ℝ) * p 208 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((8)/3 : ℝ) ≤ ((385)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 208 + ((((1 : ℚ)) : ℝ) * p 209 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((383)/144 : ℝ) ≤ ((8)/3 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 209 + ((((1 : ℚ)) : ℝ) * p 210 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((191)/72 : ℝ) ≤ ((383)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 210 + ((((1 : ℚ)) : ℝ) * p 211 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((127)/48 : ℝ) ≤ ((191)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 211 + ((((1 : ℚ)) : ℝ) * p 212 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((95)/36 : ℝ) ≤ ((127)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 212 + ((((1 : ℚ)) : ℝ) * p 213 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((379)/144 : ℝ) ≤ ((95)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 213 + ((((1 : ℚ)) : ℝ) * p 214 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((21)/8 : ℝ) ≤ ((379)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 214 + ((((1 : ℚ)) : ℝ) * p 215 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((377)/144 : ℝ) ≤ ((21)/8 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 215 + ((((1 : ℚ)) : ℝ) * p 216 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((47)/18 : ℝ) ≤ ((377)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 216 + ((((1 : ℚ)) : ℝ) * p 217 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((125)/48 : ℝ) ≤ ((47)/18 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 217 + ((((1 : ℚ)) : ℝ) * p 218 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((187)/72 : ℝ) ≤ ((125)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 218 + ((((1 : ℚ)) : ℝ) * p 219 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((373)/144 : ℝ) ≤ ((187)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 219 + ((((1 : ℚ)) : ℝ) * p 220 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((31)/12 : ℝ) ≤ ((373)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 220 + ((((1 : ℚ)) : ℝ) * p 221 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((371)/144 : ℝ) ≤ ((31)/12 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 221 + ((((1 : ℚ)) : ℝ) * p 222 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((185)/72 : ℝ) ≤ ((371)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 222 + ((((1 : ℚ)) : ℝ) * p 223 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((41)/16 : ℝ) ≤ ((185)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 223 + ((((1 : ℚ)) : ℝ) * p 224 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((23)/9 : ℝ) ≤ ((41)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 224 + ((((1 : ℚ)) : ℝ) * p 225 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((367)/144 : ℝ) ≤ ((23)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 225 + ((((1 : ℚ)) : ℝ) * p 226 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((61)/24 : ℝ) ≤ ((367)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 226 + ((((1 : ℚ)) : ℝ) * p 227 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((365)/144 : ℝ) ≤ ((61)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 227 + ((((1 : ℚ)) : ℝ) * p 228 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((91)/36 : ℝ) ≤ ((365)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 228 + ((((1 : ℚ)) : ℝ) * p 229 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((121)/48 : ℝ) ≤ ((91)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 229 + ((((1 : ℚ)) : ℝ) * p 230 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((181)/72 : ℝ) ≤ ((121)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 230 + ((((1 : ℚ)) : ℝ) * p 231 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((361)/144 : ℝ) ≤ ((181)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 231 + ((((1 : ℚ)) : ℝ) * p 232 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((5)/2 : ℝ) ≤ ((361)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 232 + ((((1 : ℚ)) : ℝ) * p 233 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((359)/144 : ℝ) ≤ ((5)/2 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 233 + ((((1 : ℚ)) : ℝ) * p 234 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((179)/72 : ℝ) ≤ ((359)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 234 + ((((1 : ℚ)) : ℝ) * p 235 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((119)/48 : ℝ) ≤ ((179)/72 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 235 + ((((1 : ℚ)) : ℝ) * p 236 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((89)/36 : ℝ) ≤ ((119)/48 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 236 + ((((1 : ℚ)) : ℝ) * p 237 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((355)/144 : ℝ) ≤ ((89)/36 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 237 + ((((1 : ℚ)) : ℝ) * p 238 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((59)/24 : ℝ) ≤ ((355)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 238 + ((((1 : ℚ)) : ℝ) * p 239 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((353)/144 : ℝ) ≤ ((59)/24 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 239 + ((((1 : ℚ)) : ℝ) * p 240 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((22)/9 : ℝ) ≤ ((353)/144 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 240 + ((((1 : ℚ)) : ℝ) * p 241 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((39)/16 : ℝ) ≤ ((22)/9 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]
  · change (((-1 : ℚ)) : ℝ) * p 241 + ((((1 : ℚ)) : ℝ) * p 242 + (0)) ≤ (((0 : ℚ)) : ℝ)
    have hyp := h.mono (show ((175)/72 : ℝ) ≤ ((39)/16 : ℝ) by norm_num)
    norm_num [p, prefixAt, aperyMass, List.sum_cons] at hyp ⊢
    all_goals linarith only [hyp]

end JSP000299.Certificates.CentralSparseH144A134M148
