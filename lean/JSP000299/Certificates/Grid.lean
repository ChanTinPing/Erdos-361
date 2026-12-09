import JSP000299.Certificates.AffineDual
import Mathlib.Tactic.Ring

namespace JSP000299.Certificates

/-- A finite chain of adjacent closed intervals reaches every point between
its initial and terminal endpoints. No monotonicity is needed for coverage:
a first upward crossing supplies an interval even in a nonmonotone chain. -/
theorem exists_adjacent (a : ℕ → ℝ) (x : ℝ) (n : ℕ) (hn : 0 < n)
    (ha : a 0 ≤ x) (hb : x ≤ a n) :
    ∃ i : ℕ, i < n ∧ a i ≤ x ∧ x ≤ a (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hx : x ≤ a n
    · by_cases hn₀ : n = 0
      · subst n
        exact ⟨0, by omega, ha, hb⟩
      · obtain ⟨i, hi, h₁, h₂⟩ := ih (by omega) hx
        exact ⟨i, by omega, h₁, h₂⟩
    · exact ⟨n, by omega, le_of_lt (lt_of_not_ge hx), hb⟩

noncomputable def outerCut (a b : ℝ) (i : ℕ) : ℝ :=
  a + (b - a) * (i : ℝ) / 20

theorem outerCovers (a b β : ℝ) (ha : a ≤ β) (hb : β ≤ b) :
    ∃ i : Fin 20, outerCut a b i ≤ β ∧ β ≤ outerCut a b (i.val + 1) := by
  have h₀ : outerCut a b 0 ≤ β := by simpa [outerCut] using ha
  have h₂₀ : β ≤ outerCut a b 20 := by
    convert hb using 1
    simp only [outerCut, Nat.cast_ofNat]
    ring
  obtain ⟨i, hi, h₁, h₂⟩ := exists_adjacent (outerCut a b) β 20 (by decide) h₀ h₂₀
  exact ⟨⟨i, hi⟩, h₁, h₂⟩

end JSP000299.Certificates
