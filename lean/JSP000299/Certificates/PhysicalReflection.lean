import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# True anchored reflection for central rectangle certificates

The original physical intervals need not be disjoint. Reflection injects the
second slice into the first interval and makes it disjoint from its selected
points because the anchored target is excluded. This is the exact finite
arithmetic behind the additional central H144/H288 rows.
-/

namespace JSP000299.Certificates

theorem reflection_capacity_nat {A B : Finset ℕ} {T lo hi : ℕ}
    (hA : A ⊆ Finset.Ioc lo hi)
    (hB : ∀ b ∈ B, b ≤ T ∧ lo < T-b ∧ T-b ≤ hi)
    (havoid : ∀ a ∈ A, ∀ b ∈ B, a+b ≠ T) :
    A.card + B.card ≤ hi-lo := by
  let R := B.image (fun b => T-b)
  have hR : R ⊆ Finset.Ioc lo hi := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨b,hb,rfl⟩
    exact Finset.mem_Ioc.mpr (hB b hb).2
  have hCard : R.card = B.card := by
    apply Finset.card_image_of_injOn
    intro b hb c hc eq
    have hbT := (hB b (Finset.mem_coe.mp hb)).1
    have hcT := (hB c (Finset.mem_coe.mp hc)).1
    change T-b = T-c at eq
    omega
  have hd : Disjoint A R := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hr
    rcases Finset.mem_image.mp hr with ⟨b,hb,rfl⟩
    have hbT := (hB b hb).1
    exact havoid (T-b) hu b hb (by omega)
  calc
    A.card + B.card = (A ∪ R).card := by
      rw [Finset.card_union_of_disjoint hd, hCard]
    _ ≤ (Finset.Ioc lo hi).card :=
      Finset.card_le_card (Finset.union_subset hA hR)
    _ = hi-lo := Nat.card_Ioc lo hi

end JSP000299.Certificates
