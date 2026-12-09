import JSP000299.SemigroupExtremum

open scoped Classical

namespace JSP000299

/-- Adjoining every integer above an omitted target does not add the target. -/
def cofiniteAbove (n : ℕ) (S : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {x | x ∈ S ∨ n < x}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (S.add_mem hx hy)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

theorem not_mem_cofiniteAbove {n : ℕ} {S : AddSubmonoid ℕ} (hn : n ∉ S) :
    n ∉ cofiniteAbove n S := by
  rintro (h | h)
  · exact hn h
  · omega

/-- A maximizing repeated-sum avoider is the positive prefix of an additive
monoid with Frobenius number exactly the target. -/
theorem exists_cofinite_maximizer {n M : ℕ} (hn : 0 < n) :
    ∃ T : AddSubmonoid ℕ, n ∉ T ∧ (∀ x, n < x → x ∈ T) ∧
      ((Finset.Icc 1 M).filter (· ∈ T)).card = repeatExtremum M n := by
  classical
  have hnonempty : (repeatAvoiders M n).Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [repeatAvoiders, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    simpa using hn.ne'
  obtain ⟨A, hA, hAsup⟩ := Finset.exists_mem_eq_sup (repeatAvoiders M n) hnonempty Finset.card
  have hAsub := (show A ⊆ Finset.Icc 1 M ∧ n ∉ AddSubmonoid.closure (↑A : Set ℕ) from by
    simpa only [repeatAvoiders, Finset.mem_filter, Finset.mem_powerset] using hA)
  let S := AddSubmonoid.closure (↑A : Set ℕ)
  let T := cofiniteAbove n S
  have hT : n ∉ T := not_mem_cofiniteAbove hAsub.2
  refine ⟨T, hT, fun x hx => Or.inr hx, ?_⟩
  let W := (Finset.Icc 1 M).filter (· ∈ T)
  have hAW : A ⊆ W := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hAsub.1 hx, Or.inl (AddSubmonoid.subset_closure hx)⟩
  have hW : W ∈ repeatAvoiders M n := by
    simp only [repeatAvoiders, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, fun H => hT ?_⟩
    exact (AddSubmonoid.closure_le.mpr (fun x hx => (Finset.mem_filter.mp hx).2)) H
  have hCard : W.card ≤ repeatExtremum M n := Finset.le_sup hW
  have hCard' : repeatExtremum M n ≤ W.card := by
    rw [repeatExtremum, hAsup]
    exact Finset.card_le_card hAW
  exact hCard.antisymm hCard'

end JSP000299
