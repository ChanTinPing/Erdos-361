import JSP000299.Certificates.OrdinaryGrid

open scoped BigOperators

namespace JSP000299.Certificates

/-- A chain of verified adjacent cells with explicit as-yet-analytic
exceptions. No unverified cell may count as a numerical success. -/
structure OrdinaryChoiceGrid (m n : ℕ) (exceptional : ℝ→Prop) where
  boundary : Fin (m+1)→ℚ
  checked : ∀ (i : Fin m) {β : ℝ} {x : Fin n→ℝ},
    (boundary i.castSucc:ℝ)≤β → β≤(boundary i.succ:ℝ) →
    OrdinaryProfile β x → (∑ j,x j)≤1 ∨ exceptional β

theorem OrdinaryChoiceGrid.profileBound {m n : ℕ} {E : ℝ→Prop}
    (d : OrdinaryChoiceGrid m n E) (hpos : 0<m) {β : ℝ} {x : Fin n→ℝ}
    (ha : (d.boundary 0:ℝ)≤β) (hb : β≤(d.boundary (Fin.last m):ℝ))
    (p : OrdinaryProfile β x) : (∑ i,x i)≤1 ∨ E β := by
  let a (k : ℕ) : ℝ := if h : k<m+1 then (d.boundary ⟨k,h⟩:ℝ) else 0
  have he (j : Fin (m+1)) : a j.val=(d.boundary j:ℝ) := by simp only [a,dif_pos j.isLt]
  have ha' : a 0≤β := by rw [←he (0 : Fin (m+1))] at ha; simpa only [Fin.val_zero] using ha
  have hb' : β≤a m := by rw [←he (Fin.last m)] at hb; simpa only [Fin.val_last] using hb
  obtain ⟨i,hi,hl,hr⟩ := exists_adjacent a β m hpos ha' hb'
  let J : Fin m := ⟨i,hi⟩
  have hl' : (d.boundary J.castSucc:ℝ)≤β := by rw [←he J.castSucc]; exact hl
  have hr' : β≤(d.boundary J.succ:ℝ) := by rw [←he J.succ]; exact hr
  exact d.checked J hl' hr' p

end JSP000299.Certificates
