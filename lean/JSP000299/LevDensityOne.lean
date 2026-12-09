import JSP000299.LevGeneration
import JSP000299.LevGrowthBase
import JSP000299.LevIntervalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Pointwise

namespace JSP000299

private theorem dense_add_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (hB : Fintype.card G < 2 * B.card) : B + B = Finset.univ := by
  ext r
  simp only [Finset.mem_univ, iff_true]
  by_contra! hno
  let W := B.image (fun x : G => r - x)
  have hW : W.card = B.card :=
    Finset.card_image_of_injective B (by
      intro x y h
      exact neg_injective (add_left_cancel (show r + -x = r + -y from by
        simpa only [sub_eq_add_neg] using h)))
  have hd : Disjoint B W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxW
    exact hno (Finset.mem_add.mpr ⟨_, hx, y, hy, sub_add_cancel _ _⟩)
  have hcard := Finset.card_le_univ (B ∪ W)
  rw [Finset.card_union_of_disjoint hd, hW] at hcard
  omega

private theorem cast_image_add {G : Type*} [AddGroupWithOne G] [DecidableEq G]
    (A B : Finset ℕ) :
    (A + B).image (fun x : ℕ => (x : G)) =
      A.image (fun x : ℕ => (x : G)) + B.image (fun x : ℕ => (x : G)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hzx⟩ := Finset.mem_image.mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_add.mpr ⟨(u : G), Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      (v : G), Finset.mem_image.mpr ⟨v, hv, rfl⟩, (Nat.cast_add u v).symm.trans hzx⟩
  · intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨u + v, Finset.mem_add.mpr ⟨u, hu, v, hv, rfl⟩,
      (Nat.cast_add u v).trans hxy⟩

/-- Dense normalized sets have every residue in their double sumset, and hence
gain at least one new representative for every residue. This is the entire
growth input in the `κ=1` case of Lev's exact interval theorem. -/
theorem dense_normalized_twofold_card (A : Finset ℕ) {l : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hdense : l < 2 * (A.card - 1)) :
    A.card + l ≤ (A + A).card := by
  classical
  letI : NeZero l := ⟨hl0.ne'⟩
  let B := A.image (fun x : ℕ => (x : ZMod l))
  have hB : B.card = A.card - 1 := card_cast_image_of_normalized A hl0 hA h0 hl
  have hsize : Fintype.card (ZMod l) < 2 * B.card := by simpa only [ZMod.card, hB] using hdense
  have hfull : (A + A).image (fun x : ℕ => (x : ZMod l)) = Finset.univ :=
    (cast_image_add A A).trans (dense_add_eq_univ B hsize)
  have hstep := card_image_add_card_le_of_period_shift A (A + A) hl0
    (fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩)
    (fun x hx => Finset.mem_add.mpr ⟨x, hx, l, hl, rfl⟩)
  rw [hfull, Finset.card_univ, ZMod.card, Nat.add_comm] at hstep
  exact hstep

/-- Exactly `k` integer summands, with repetitions, encoded as a pointwise sum. -/
def integerFolds (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => A + integerFolds A k

@[simp] theorem integerFolds_one (A : Finset ℤ) : integerFolds A 1 = A := by
  simp [integerFolds, Finset.singleton_zero]

@[simp] theorem integerFolds_two (A : Finset ℤ) : integerFolds A 2 = A + A := by
  change A + integerFolds A 1 = A + A
  rw [integerFolds_one]

/-- Integer cast of a normalized dense natural-number set. Its size is `p`;
the distance from each extremal endpoint is `2l−2p+2` at every fold `k≥2`. -/
theorem dense_normalized_integer_folds (A : Finset ℕ) {l : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hdense : l < 2 * (A.card - 1)) :
    ∀ k : ℕ, 2 ≤ k →
      Finset.Icc (2 * (l : ℤ) - 2 * (A.card : ℤ) + 2)
        ((k : ℤ) * (l : ℤ) - (2 * (l : ℤ) - 2 * (A.card : ℤ) + 2)) ⊆
      integerFolds (A.image (fun x : ℕ => (x : ℤ))) k := by
  classical
  let B := A.image (fun x : ℕ => (x : ℤ))
  let L : ℤ := l
  let p : ℤ := A.card
  let C : ℤ := 2 * L - 2 * p + 2
  have hL : 0 ≤ L := by positivity
  have hdensity : L + 1 < 2 * p := by
    have hs : 1 ≤ A.card := Finset.one_le_card.mpr ⟨0, h0⟩
    have h1 : (A.card - 1 : ℕ) + 1 = A.card := Nat.sub_add_cancel hs
    have h₂ : (l : ℤ) < 2 * ((A.card - 1 : ℕ) : ℤ) := by exact_mod_cast hdense
    have h₃ : ((A.card - 1 : ℕ) : ℤ) + 1 = (A.card : ℤ) := by exact_mod_cast h1
    dsimp [L, p]
    omega
  have hC : C ≤ L := by dsimp [C]; omega
  have hB : B ⊆ Finset.Icc 0 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨by positivity, by change (y : ℤ) ≤ (l : ℤ); exact_mod_cast (Finset.mem_Icc.mp (hA hy)).2⟩
  have hBB : B + B ⊆ Finset.Icc 0 (2 * L) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨hu0, huL⟩ := Finset.mem_Icc.mp (hB hu)
    obtain ⟨hv0, hvL⟩ := Finset.mem_Icc.mp (hB hv)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hBp : B.card = A.card := Finset.card_image_of_injective _ Int.ofNat_injective
  have hBBsize : p + L ≤ ((B + B).card : ℤ) := by
    have heq : (B+B).card = (A+A).card :=
      (congrArg Finset.card (cast_image_add A A)).symm.trans
        (Finset.card_image_of_injective _ Int.ofNat_injective)
    dsimp [p, L]
    rw [heq]
    exact_mod_cast dense_normalized_twofold_card A hl0 hA h0 hl hdense
  have h2 : Finset.Icc C (2 * L - C) ⊆ integerFolds B 2 := by
    rw [integerFolds_two]
    have h := central_interval_of_card_sum B B L L (2 * p) hL hB hB
      (by rw [hBp]; dsimp [p]; omega) (by simpa using hdensity)
    have hleft : L + L - 2*p + 2 = C := by dsimp [C]; omega
    have hright : 2*p - 2 = 2*L - C := by dsimp [C]; omega
    simpa only [hleft, hright] using h
  have h3 : Finset.Icc C (3 * L - C) ⊆ integerFolds B 3 := by
    change Finset.Icc C (3 * L - C) ⊆ B + integerFolds B 2
    rw [integerFolds_two]
    have hspan : max L (2*L) + 1 < 2*p+L := by rw [max_eq_right (by omega)]; omega
    have h := central_interval_of_card_sum B (B+B) L (2*L) (2*p+L) hL hB hBB
      (by rw [hBp]; change 2 * p + L ≤ p + ((B+B).card : ℤ); omega) hspan
    have hleft : L + 2*L - (2*p+L) + 2 = C := by dsimp [C]; omega
    have hright : 2*p+L - 2 = 3*L - C := by dsimp [C]; omega
    simpa only [hleft, hright] using h
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨0,h0,by simp⟩
  have hBL : L ∈ B := Finset.mem_image.mpr ⟨l,hl,rfl⟩
  have hrest : ∀ j : ℕ, Finset.Icc C ((((j + 3 : ℕ) : ℤ)) * L - C) ⊆ integerFolds B (j + 3) := by
    intro j
    induction j with
    | zero => simpa using h3
    | succ j ih =>
        have hspan : L ≤ (((j + 3 : ℕ) : ℤ) * L - C) - C + 1 := by
          have hj : 0 ≤ (j : ℤ) * L := mul_nonneg (by positivity) hL
          simp only [Nat.cast_add, Nat.cast_ofNat]
          nlinarith
        have grow := interval_extend_by_endpoints B (integerFolds B (j + 3)) C
          (((j + 3 : ℕ) : ℤ) * L - C) L hB0 hBL hL hspan ih
        change Finset.Icc C (((j + 1 + 3 : ℕ) : ℤ) * L - C) ⊆ B + integerFolds B (j + 3)
        have heq : (((j + 1 + 3 : ℕ) : ℤ) * L - C) =
            (((j + 3 : ℕ) : ℤ) * L - C) + L := by
          simp only [Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [heq]
        exact grow
  intro k hk
  by_cases h : k = 2
  · subst k; exact h2
  · have heq : k - 3 + 3 = k := Nat.sub_add_cancel (by omega)
    have h := hrest (k - 3)
    rw [heq] at h
    exact h

end JSP000299
