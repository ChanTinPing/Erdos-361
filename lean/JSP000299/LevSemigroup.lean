import JSP000299.LevExactInterval

open scoped Pointwise

namespace JSP000299

theorem addFold_affine_mem (S : AddSubmonoid ℕ) (A : Finset ℕ) (a g : ℕ)
    (hA : ∀ x ∈ A, a + g * x ∈ S) (h : ℕ) {u : ℕ} (hu : u ∈ addFolds A h) :
    h * a + g * u ∈ S := by
  induction h generalizing u with
  | zero =>
      have hu' : u = 0 := by simpa using hu
      subst u
      simp
  | succ h ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
      have hw := S.add_mem (hA x hx) (ih hy)
      have heq : (h + 1) * a + g * (x + y) = (a + g * x) + (h * a + g * y) := by ring
      rwa [heq]

/-- The shifted and dilated Lev interval forces membership in the actual
semigroup. In particular, a forbidden n cannot lie in any such interval on
its correct residue class. This uses repeated sums, not distinct subset sums. -/
theorem lev_interval_forces_semigroup_mem (S : AddSubmonoid ℕ) (A : Finset ℕ)
    {a g l κ h n : ℕ} (hl0 : 0 < l) (hnorm : A ⊆ Finset.Icc 0 l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hgcd : A.gcd id = 1)
    (hκ0 : 1 ≤ κ) (hκlo : κ * (A.card - 2) + 1 ≤ l)
    (hκhi : l ≤ (κ + 1) * (A.card - 2) + 1)
    (hh : 2 * κ ≤ h) (hA : ∀ x ∈ A, a + g * x ∈ S)
    (t : ℤ) (ht : (n : ℤ) = (h : ℤ) * a + (g : ℤ) * t)
    (htI : let C : ℤ := (κ : ℤ) * (2 * (l : ℤ) -
        ((κ : ℤ) + 1) * ((A.card - 2 : ℕ) : ℤ) - 2)
      t ∈ Finset.Icc C ((h : ℤ) * l - C)) :
    n ∈ S := by
  have hrep := lev_normalized_exact_interval A hl0 hnorm h0 hl hgcd hκ0 hκlo hκhi h hh htI
  rw [← cast_image_addFolds] at hrep
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hrep
  have hnu : n = h * a + g * u := by exact_mod_cast ht
  rw [hnu]
  exact addFold_affine_mem S A a g hA h hu

end JSP000299
