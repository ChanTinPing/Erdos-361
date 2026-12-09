import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

open scoped Pointwise

namespace JSP000299

/-- Exactly k summands, in contrast to pointwise scalar dilation. -/
def addFolds {G : Type*} [AddMonoid G] [DecidableEq G]
    (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => A + addFolds A k

@[simp] theorem addFolds_zero {G : Type*} [AddMonoid G] [DecidableEq G]
    (A : Finset G) : addFolds A 0 = {0} := rfl

theorem addFolds_succ {G : Type*} [AddMonoid G] [DecidableEq G]
    (A : Finset G) (k : ℕ) : addFolds A (k + 1) = A + addFolds A k := rfl

theorem zero_mem_addFolds {G : Type*} [AddMonoid G] [DecidableEq G]
    {A : Finset G} (h0 : 0 ∈ A) (k : ℕ) : 0 ∈ addFolds A k := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact Finset.mem_add.mpr ⟨0, h0, 0, ih, zero_add 0⟩

theorem cast_image_addFolds {G : Type*} [AddGroupWithOne G] [DecidableEq G]
    (A : Finset ℕ) (k : ℕ) :
    (addFolds A k).image (fun x : ℕ => (x : G)) = addFolds (A.image (fun x : ℕ => (x : G))) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [addFolds_succ, addFolds_succ, ← ih]
    exact Finset.image_add (Nat.castAddMonoidHom G)

private theorem nat_add_card_of_nonempty (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a := A.max' hA
  let b := B.min' hB
  have ha : a ∈ A := Finset.max'_mem _ _
  have hb : b ∈ B := Finset.min'_mem _ _
  let U := A.image (· + b)
  let V := (B.erase b).image (a + ·)
  have hU : U.card = A.card := Finset.card_image_of_injective _ (fun _ _ hz => Nat.add_right_cancel hz)
  have hV : V.card = B.card - 1 := (Finset.card_image_of_injective _
    (fun _ _ hz => Nat.add_left_cancel hz)).trans (Finset.card_erase_of_mem hb)
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro z hzU hzV
    obtain ⟨x, hx, hzx⟩ := Finset.mem_image.mp hzU
    obtain ⟨y, hy, hzy⟩ := Finset.mem_image.mp hzV
    obtain ⟨hyb, hyB⟩ := Finset.mem_erase.mp hy
    have hxa : x ≤ a := Finset.le_max' A x hx
    have hby : b ≤ y := Finset.min'_le B y hyB
    change x + b = z at hzx
    change a + y = z at hzy
    omega
  have huv : U ∪ V ⊆ A + B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_add.mpr ⟨y, hy, b, hb, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_add.mpr ⟨a, ha, y, (Finset.mem_erase.mp hy).2, rfl⟩
  have h := Finset.card_le_card huv
  rw [Finset.card_union_of_disjoint hd, hU, hV] at h
  omega

section Coset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A finite translated copy of a subgroup, represented by the finset Hf. -/
def finCoset (Hf : Finset G) (b : G) : Finset G := Hf.image (b + ·)

theorem finCoset_card (Hf : Finset G) (b : G) : (finCoset Hf b).card = Hf.card :=
  Finset.card_image_of_injective _ (fun _ _ heq => add_left_cancel heq)

theorem mem_finCoset {H : AddSubgroup G} {Hf : Finset G}
    (hH : ∀ x, x ∈ Hf ↔ x ∈ H) {x b : G} :
    x ∈ finCoset Hf b ↔ x - b ∈ H := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa [add_sub_cancel_left] using (hH y).mp hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x - b, (hH _).mpr hx, by abel⟩

/-- Every occupied fibre contains at least |B| + |H| − |B + H| residues. -/
theorem le_inter_coset_card (B Hf : Finset G) {b : G}
    (hb : b ∈ B) (h0 : (0 : G) ∈ Hf) :
    B.card + Hf.card ≤ (B + Hf).card + (B ∩ finCoset Hf b).card := by
  let C := finCoset Hf b
  have hC : C ⊆ B + Hf := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨b, hb, y, hy, rfl⟩
  have hsub : B \ C ⊆ (B + Hf) \ C := by
    intro x hx
    obtain ⟨hxB, hxC⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨x, hxB, 0, h0, add_zero x⟩, hxC⟩
  have hs := Finset.card_le_card hsub
  have he := Finset.card_sdiff_add_card_eq_card hC
  have hi := Finset.card_sdiff_add_card_eq_card (show B ∩ C ⊆ B from Finset.inter_subset_left)
  have hdiff : B \ (B ∩ C) = B \ C := by ext x; simp
  rw [hdiff] at hi
  change B.card + Hf.card ≤ (B + Hf).card + (B ∩ C).card
  rw [show Hf.card = C.card from (finCoset_card Hf b).symm]
  omega

/-- Choose the physical fibre in each summand of a given residue. Their Minkowski
sum stays in one coset and gains the sum of all fibre increments. -/
theorem thick_sum_fibre (f : ℕ →+ G) (A : Finset ℕ) (H : AddSubgroup G) (Hf : Finset G)
    (hH : ∀ x, x ∈ Hf ↔ x ∈ H) (d : ℕ)
    (hsmall : ∀ b ∈ A.image f, d + 1 ≤ (A.image f ∩ finCoset Hf b).card) :
    ∀ (k : ℕ) (r : G), r ∈ addFolds (A.image f) k →
      ∃ W : Finset ℕ, W ⊆ addFolds A k ∧ (∀ x ∈ W, f x ∈ finCoset Hf r) ∧
        k * d + 1 ≤ W.card := by
  classical
  intro k
  induction k with
  | zero =>
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      subst r
      refine ⟨{0}, by simp, ?_, by simp⟩
      intro x hx
      have hx0 := Finset.mem_singleton.mp hx
      subst x
      exact (mem_finCoset hH).mpr (by simp)
  | succ k ih =>
      intro r hr
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hr
      obtain ⟨W, hW, hmod, hsize⟩ := ih z hz
      let U := A.filter (fun x => f x ∈ finCoset Hf y)
      have huim : U.image f = A.image f ∩ finCoset Hf y := by
        ext x
        constructor
        · intro hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hwA, hwy⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨w, hwA, rfl⟩, hwy⟩
        · intro hx
          obtain ⟨hxA, hxy⟩ := Finset.mem_inter.mp hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxA
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hxy⟩, rfl⟩
      have husize : d + 1 ≤ U.card := (hsmall y hy).trans (huim ▸ Finset.card_image_le)
      have hUn : U.Nonempty := Finset.card_pos.mp (by omega)
      have hWn : W.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨U + W, Finset.add_subset_add (Finset.filter_subset _ _) hW, ?_, ?_⟩
      · intro x hx
        obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hx
        have hh := H.add_mem ((mem_finCoset hH).mp (Finset.mem_filter.mp hu).2)
          ((mem_finCoset hH).mp (hmod w hw))
        apply (mem_finCoset hH).mpr
        rw [map_add]
        convert hh using 1; abel
      · have hsum := nat_add_card_of_nonempty U W hUn hWn
        rw [Nat.succ_mul]
        omega

end Coset
end JSP000299
