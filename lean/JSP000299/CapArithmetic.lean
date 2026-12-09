import JSP000299.Definitions

namespace JSP000299
open Erdos361.Statement

theorem extremum_ge_card {M n : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hav : Avoids A n) : A.card ≤ extremum M n := by
  classical
  apply Finset.le_sup
  simp only [Avoiders, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA, hav⟩

theorem extremum_mono {M N : ℕ} (hMN : M ≤ N) (n : ℕ) :
    extremum M n ≤ extremum N n := by
  classical
  apply Finset.sup_le
  intro A hA
  simp only [Avoiders, Finset.mem_filter, Finset.mem_powerset] at hA
  exact extremum_ge_card A
    (fun x hx => let p := Finset.mem_Icc.mp (hA.1 hx); Finset.mem_Icc.mpr ⟨p.1, p.2.trans hMN⟩)
    hA.2

/-- The exact cap Lipschitz estimate needed to interpolate between rational crossings. -/
theorem extremum_le_add_capdiff (M N n : ℕ) :
    extremum N n ≤ extremum M n + (N - M) := by
  classical
  apply Finset.sup_le
  intro A hA
  simp only [Avoiders, Finset.mem_filter, Finset.mem_powerset] at hA
  let L := A.filter fun x => x ≤ M
  let H := A.filter fun x => ¬ x ≤ M
  have hL : L ⊆ A := Finset.filter_subset _ _
  have hLcap : L ⊆ Finset.Icc 1 M := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA.1 hx'.1)).1, hx'.2⟩
  have hLavoid : Avoids L n := fun B hB hsum => hA.2 B (hB.trans hL) hsum
  have hHcap : H ⊆ Finset.Ioc M N := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hx'.2, (Finset.mem_Icc.mp (hA.1 hx'.1)).2⟩
  have hHcard : H.card ≤ N - M := (Finset.card_le_card hHcap).trans_eq (Nat.card_Ioc M N)
  have hsum : L.card + H.card = A.card := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ M)
  rw [← hsum]
  exact Nat.add_le_add (extremum_ge_card L hLcap hLavoid) hHcard

/-- Finite arithmetic checks of the six nonreciprocal crossing constants. -/
theorem benchmark_crossings :
    benchmark (79 / 280) = 1 / 20 ∧
    benchmark (921 / 3080) = 3 / 56 ∧
    benchmark (67 / 220) = 3 / 55 ∧
    benchmark (23 / 60) = 1 / 12 ∧
    benchmark (59 / 140) = 1 / 10 ∧
    benchmark (37 / 84) = 3 / 28 ∧
    benchmark (1 / 2) = 1 / 6 := by
  norm_num [benchmark, lowerHalf]

end JSP000299
