import JSP000299.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace JSP000299

/-- A positive target outside an additive submonoid is not a distinct subset sum
of any finite subset of it. -/
theorem avoids_of_subset_submonoid (n : ℕ) (S : AddSubmonoid ℕ)
    (hn : n ∉ S) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S) :
    Erdos361.Statement.Avoids A n := by
  intro B hB hsum
  exact (hn (hsum ▸ S.sum_mem (fun b hb => hA b (hB hb)))).elim

private def SymmetricPred (n : ℕ) (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  (2 * x < n ∧ x ∈ S) ∨ (n < 2 * x ∧ (n < x ∨ n - x ∉ S))

private theorem symmetricPred_of_gt (n : ℕ) (S : AddSubmonoid ℕ)
    {x : ℕ} (hx : n < x) : SymmetricPred n S x :=
  Or.inr ⟨by omega, Or.inl hx⟩

private theorem symmetricPred_low_high (n : ℕ) (S : AddSubmonoid ℕ)
    {a b : ℕ} (ha : a ∈ S) (hb : n < 2 * b) (hgap : n - b ∉ S) :
    SymmetricPred n S (a + b) := by
  by_cases hbig : n < a + b
  · exact symmetricPred_of_gt n S hbig
  · refine Or.inr ⟨by omega, Or.inr ?_⟩
    intro hrem
    apply hgap
    have heq : a + (n - (a + b)) = n - b := by omega
    exact heq ▸ S.add_mem ha hrem

private theorem symmetricPred_add (n : ℕ) (S : AddSubmonoid ℕ) (hnS : n ∉ S)
    {a b : ℕ} (ha : SymmetricPred n S a) (hb : SymmetricPred n S b) :
    SymmetricPred n S (a + b) := by
  rcases ha with ⟨haL, haS⟩ | ⟨haH, haBig | haGap⟩
  · rcases hb with ⟨hbL, hbS⟩ | ⟨hbH, hbBig | hbGap⟩
    · have hsum := S.add_mem haS hbS
      by_cases hlo : 2 * (a + b) < n
      · exact Or.inl ⟨hlo, hsum⟩
      by_cases hhi : n < 2 * (a + b)
      · refine Or.inr ⟨hhi, Or.inr ?_⟩
        intro hrem
        have heq : (a + b) + (n - (a + b)) = n := by omega
        exact hnS (heq ▸ S.add_mem hsum hrem)
      · have heq : (a + b) + (a + b) = n := by omega
        exact (hnS (heq ▸ S.add_mem hsum hsum)).elim
    · exact symmetricPred_of_gt n S (by omega)
    · exact symmetricPred_low_high n S haS hbH hbGap
  · exact symmetricPred_of_gt n S (by omega)
  · rcases hb with ⟨hbL, hbS⟩ | ⟨hbH, _⟩
    · rw [Nat.add_comm]
      exact symmetricPred_low_high n S hbS haH haGap
    · exact symmetricPred_of_gt n S (by omega)

/-- Keep every low element already present, choose the opposite point in
each otherwise empty complementary pair, and include every integer above
the target. The midpoint stays out, including at even targets. -/
def symmetricCompletion (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) : AddSubmonoid ℕ where
  carrier := {x | SymmetricPred n S x}
  zero_mem' := Or.inl ⟨by omega, S.zero_mem⟩
  add_mem' := symmetricPred_add n S hnS

theorem symmetricCompletion_mem_low (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) {x : ℕ} (hx : 2 * x < n) :
    x ∈ symmetricCompletion n S hn hnS ↔ x ∈ S := by
  change SymmetricPred n S x ↔ x ∈ S
  constructor
  · rintro (⟨_, hxS⟩ | ⟨hxH, _⟩)
    · exact hxS
    · omega
  · intro hxS
    exact Or.inl ⟨hx, hxS⟩

theorem symmetricCompletion_mem_partner (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) {x : ℕ} (hx : 2 * x < n) :
    n - x ∈ symmetricCompletion n S hn hnS ↔ x ∉ S := by
  change SymmetricPred n S (n - x) ↔ x ∉ S
  have heq : n - (n - x) = x := by omega
  constructor
  · rintro (⟨hxL, _⟩ | ⟨_, hxGt | hxNo⟩)
    · omega
    · omega
    · simpa only [heq] using hxNo
  · intro hxNo
    refine Or.inr ⟨by omega, Or.inr ?_⟩
    simpa only [heq] using hxNo

theorem symmetricCompletion_not_mem_midpoint (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) {x : ℕ} (hx : 2 * x = n) :
    x ∉ symmetricCompletion n S hn hnS := by
  change ¬ SymmetricPred n S x
  rintro (⟨hxL, _⟩ | ⟨hxH, _⟩) <;> omega

theorem symmetricCompletion_not_mem_target (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) :
    n ∉ symmetricCompletion n S hn hnS := by
  have h0 := symmetricCompletion_mem_partner n S hn hnS (x := 0) (by omega)
  exact fun h => (h0.mp (by simpa only [Nat.sub_zero] using h)) S.zero_mem

theorem symmetricCompletion_mem_above (n : ℕ) (S : AddSubmonoid ℕ) (hn : 0 < n)
    (hnS : n ∉ S) {x : ℕ} (hx : n < x) :
    x ∈ symmetricCompletion n S hn hnS :=
  symmetricPred_of_gt n S hx

end JSP000299
