import JSP000299.Certificates.Grid
import JSP000299.Certificates.OrdinaryCertificate

open scoped BigOperators

namespace JSP000299.Certificates

structure OrdinaryGrid (m n : ℕ) where
  boundary : Fin (m+1) → ℚ
  checked : ∀ (i : Fin m) {β : ℝ} {x : Fin n → ℝ},
    (boundary i.castSucc : ℝ) ≤ β → β ≤ (boundary i.succ : ℝ) →
    OrdinaryProfile β x → (∑ j, x j) ≤ 1

theorem OrdinaryGrid.profileBound {m n : ℕ} (d : OrdinaryGrid m n)
    (hpos : 0<m) {β : ℝ} {x : Fin n → ℝ}
    (ha : (d.boundary 0:ℝ) ≤ β) (hb : β ≤ (d.boundary (Fin.last m):ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ 1 := by
  let a (k : ℕ) : ℝ := if h : k<m+1 then (d.boundary ⟨k,h⟩:ℝ) else 0
  have he (j : Fin (m+1)) : a j.val = (d.boundary j : ℝ) := by
    simp only [a, dif_pos j.isLt]
  have ha' : a 0 ≤ β := by
    rw [← he (0 : Fin (m+1))] at ha
    simpa only [Fin.val_zero] using ha
  have hb' : β ≤ a m := by
    rw [← he (Fin.last m)] at hb
    simpa only [Fin.val_last] using hb
  obtain ⟨i,hi,hl,hr⟩ := exists_adjacent a β m hpos ha' hb'
  let I : Fin m := ⟨i,hi⟩
  have hl' : (d.boundary I.castSucc:ℝ) ≤ β := by
    rw [← he I.castSucc]
    exact hl
  have hr' : β ≤ (d.boundary I.succ:ℝ) := by
    rw [← he I.succ]
    exact hr
  exact d.checked I hl' hr' p

end JSP000299.Certificates
