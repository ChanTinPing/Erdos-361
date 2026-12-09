import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fintype.Card
import MiscYD.AddCombi.Kneser.Kneser

open scoped Pointwise

namespace JSP000299
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Minkowski sum, with the neutral singleton in the empty case. -/
def rowSum : List (Finset G) → Finset G
  | [] => {0}
  | s :: ss => s + rowSum ss

theorem zero_mem_rowSum (sets : List (Finset G)) (hzero : ∀ s ∈ sets, (0 : G) ∈ s) :
    (0 : G) ∈ rowSum sets := by
  induction sets with
  | nil => exact Finset.mem_singleton_self _
  | cons s ss ih =>
      exact Finset.mem_add.mpr ⟨0, hzero s (by simp), 0, ih (fun t ht => hzero t (by simp [ht])),
        zero_add 0⟩

private theorem rowSum_singleton (s : Finset G) : rowSum [s] = s := by
  ext x
  change x ∈ s + ({0} : Finset G) ↔ x ∈ s
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_add.mp h
    have hz0 : z = 0 := Finset.mem_singleton.mp hz
    simpa [hz0, ← hyz] using hy
  · intro hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, Finset.mem_singleton_self _, add_zero x⟩

private theorem card_le_card_addStab (s t : Finset G) (ht : t.Nonempty) :
    s.card ≤ (s + t.addStab).card := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, ht.zero_mem_addStab, add_zero x⟩

/-- Iterated Kneser inequality with a single stabilizer, that of the full row. -/
theorem row_card_sum_le (sets : List (Finset G)) (hzero : ∀ s ∈ sets, (0 : G) ∈ s) :
    (sets.map Finset.card).sum ≤
      (rowSum sets).card + (sets.length - 1) * (rowSum sets).addStab.card := by
  induction sets with
  | nil => simp [rowSum]
  | cons s ss ih =>
      cases ss with
      | nil => simp [rowSum_singleton]
      | cons t ts =>
          let p : Finset G := rowSum (t :: ts)
          let u : Finset G := s + p
          let B := u.addStab.card
          have hs : s.Nonempty := ⟨0, hzero s (by simp)⟩
          have hp : p.Nonempty := ⟨0, zero_mem_rowSum (t :: ts) (fun v hv => hzero v (by simp [hv]))⟩
          have hu : u.Nonempty := ⟨0, Finset.mem_add.mpr ⟨0, hzero s (by simp), 0,
            zero_mem_rowSum (t :: ts) (fun v hv => hzero v (by simp [hv])), zero_add 0⟩⟩
          have hf : (p.addStab).card ≤ B :=
            Finset.card_le_card (Finset.subset_addStab_add_right hs)
          have hmain : s.card + p.card ≤ u.card + B :=
            (Nat.add_le_add (card_le_card_addStab s u hu) (card_le_card_addStab p u hu)).trans
              (Finset.add_kneser (s := s) (t := p))
          have hprev := ih (fun v hv => hzero v (by simp [hv]))
          change ((t :: ts).map Finset.card).sum ≤ p.card + ((t :: ts).length - 1) * p.addStab.card at hprev
          have hm := Nat.mul_le_mul_left ((t :: ts).length - 1) hf
          have hpLen : 1 ≤ (t :: ts).length := by simp
          have hwrap : ((t :: ts).length - 1) * B + B = (t :: ts).length * B := by
            rw [← Nat.succ_mul]
            congr 1
          change s.card + ((t :: ts).map Finset.card).sum ≤ u.card + ((s :: t :: ts).length - 1) * B
          have hLength : (s :: t :: ts).length - 1 = (t :: ts).length := by simp
          rw [hLength]
          omega

/-- An omitted group element excludes a full coset of the row's stabilizer. -/
theorem addStab_card_add_card_le_of_omission [Fintype G] (A : Finset G)
    (hA : A.Nonempty) {r : G} (hr : r ∉ A) :
    A.addStab.card + A.card ≤ Fintype.card G := by
  let B := A.addStab.image (fun z : G => z + r)
  have hBcard : B.card = A.addStab.card :=
    Finset.card_image_of_injective _ (fun _ _ hz => add_right_cancel hz)
  have hd : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro x hx hA'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyfix := (Finset.mem_addStab hA).mp hy
    have hIn : y + r ∈ y +ᵥ A := by rwa [hyfix]
    obtain ⟨z, hz, hEq⟩ := Finset.mem_vadd_finset.mp hIn
    change y + z = y + r at hEq
    exact hr ((add_left_cancel hEq) ▸ hz)
  rw [← hBcard, ← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_univ _

/-- Conversion of the forbidden-residue statement into the finite row budget.
A subsequent quotient-order argument turns the stabilizer term into the
uniform small error on deeply divisible indices. -/
theorem row_card_sum_le_of_omission [Fintype G] (sets : List (Finset G))
    (hzero : ∀ s ∈ sets, (0 : G) ∈ s) (hlen : 2 ≤ sets.length)
    {r : G} (hr : r ∉ rowSum sets) :
    (sets.map Finset.card).sum ≤ Fintype.card G +
      (sets.length - 2) * (rowSum sets).addStab.card := by
  let H := (rowSum sets).addStab.card
  have hsum := row_card_sum_le sets hzero
  have hcoset := addStab_card_add_card_le_of_omission (rowSum sets)
    ⟨0, zero_mem_rowSum sets hzero⟩ hr
  change H + (rowSum sets).card ≤ Fintype.card G at hcoset
  change (sets.map Finset.card).sum ≤ (rowSum sets).card + (sets.length - 1) * H at hsum
  change (sets.map Finset.card).sum ≤ Fintype.card G + (sets.length - 2) * H
  have hsplit : (sets.length - 1) * H = (sets.length - 2) * H + H := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

end JSP000299
