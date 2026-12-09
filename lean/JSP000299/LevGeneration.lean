import Lean.Elab.Tactic.Omega
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Finset

namespace JSP000299

private theorem cast_gcd_mem_subgroup {m : ℕ} (H : AddSubgroup (ZMod m)) {x y : ℕ}
    (hx : (x : ZMod m) ∈ H) (hy : (y : ZMod m) ∈ H) :
    ((Nat.gcd x y : ℕ) : ZMod m) ∈ H := by
  have hcast := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab x y)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hcast
  have h₁ := H.zsmul_mem hx (Nat.gcdA x y)
  have h₂ := H.zsmul_mem hy (Nat.gcdB x y)
  have hsum := H.add_mem h₁ h₂
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_comm _ (x : ZMod m), mul_comm _ (y : ZMod m)] at hsum
  exact hcast.symm ▸ hsum

/-- A set of gcd one generates the full additive residue group, in the form
needed when a stabilizer contains every one of its residues. -/
theorem le_subgroup_of_cast_members_eq_top {m : ℕ} [NeZero m]
    (H : AddSubgroup (ZMod m)) (A : Finset ℕ) (hgcd : A.gcd id = 1)
    (hA : ∀ x ∈ A, (x : ZMod m) ∈ H) :
    H = ⊤ := by
  classical
  have hGC : ∀ B : Finset ℕ, (∀ x ∈ B, (x : ZMod m) ∈ H) →
      ((B.gcd id : ℕ) : ZMod m) ∈ H := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; simpa using H.zero_mem
    | insert x B _ ih =>
        intro hB
        rw [Finset.gcd_insert]
        exact cast_gcd_mem_subgroup H (hB x (Finset.mem_insert_self _ _))
          (ih (fun y hy => hB y (Finset.mem_insert_of_mem hy)))
  have h1 : (1 : ZMod m) ∈ H := by simpa [hgcd] using hGC A hA
  apply top_unique
  intro z _
  have hz := H.nsmul_mem h1 z.val
  simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hz

/-- Reducing a normalized integer set modulo its positive endpoint identifies
exactly the two endpoints. -/
theorem card_cast_image_of_normalized (A : Finset ℕ) {l : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A) :
    (A.image (fun x : ℕ => (x : ZMod l))).card = A.card - 1 := by
  classical
  let B := A.erase l
  have hI : (A.image (fun x : ℕ => (x : ZMod l))) = B.image (fun x : ℕ => (x : ZMod l)) := by
    apply Finset.Subset.antisymm
    · intro r hr
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
      by_cases h : x = l
      · refine Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by omega, h0⟩, ?_⟩
        simpa [h] using hxr
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩, hxr⟩
    · exact Finset.image_subset_image (Finset.erase_subset l A)
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod l)) (↑B : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hxn, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyn, hyA⟩ := Finset.mem_erase.mp hy
    have hxl := lt_of_le_of_ne (Finset.mem_Icc.mp (hA hxA)).2 hxn
    have hyl := lt_of_le_of_ne (Finset.mem_Icc.mp (hA hyA)).2 hyn
    simpa only [ZMod.val_natCast_of_lt hxl, ZMod.val_natCast_of_lt hyl] using congrArg ZMod.val hxy
  rw [hI, Finset.card_image_of_injOn hinj]
  exact Finset.card_erase_of_mem hl

end JSP000299
