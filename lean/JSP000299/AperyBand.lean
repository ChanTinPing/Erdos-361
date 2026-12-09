import JSP000299.Apery

open scoped Classical

namespace JSP000299

/-- The selected integers in the closed prefix, including zero. -/
noncomputable def closedPrefix (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 E).filter (· ∈ S)

/-- In a terminal window of width `a`, every present prefix residue has exactly
one representative. In particular this identity uses the genuine modulus `a∈S`
and includes residue zero. -/
theorem aperyPrefix_card_eq_last (S : AddSubmonoid ℕ) {a E : ℕ}
    (ha0 : 0 < a) (ha : a ∈ S) (haE : a ≤ E) :
    (aperyPrefix S a E).card = ((Finset.Ioc (E - a) E).filter (· ∈ S)).card := by
  classical
  let L := (Finset.Ioc (E - a) E).filter (· ∈ S)
  have heq : aperyPrefix S a E = L.image (fun x : ℕ => (x : ZMod a)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
      have hxS := (Finset.mem_filter.mp hx).2
      have hxE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      let z := E - (E - x) % a
      have hrem := Nat.mod_lt (E - x) ha0
      have hrem' := Nat.mod_le (E - x) a
      have hz : z = x + a * ((E - x) / a) := by
        have hd := Nat.mod_add_div (E - x) a
        dsimp [z]
        omega
      have hxz : x ≤ z := by rw [hz]; omega
      have hcong : x ≡ z [MOD a] := (Nat.modEq_iff_dvd' hxz).mpr
        ⟨(E - x) / a, by rw [hz]; omega⟩
      have hzS := target_mem_of_modEq S ha hxS hxz hcong
      have hzr : (z : ZMod a) = r := by
        rw [hz, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hxr]
      apply Finset.mem_image.mpr
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, hzS⟩, hzr⟩
      dsimp [z]
      omega
    · intro hr
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
      have hxI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxI.2⟩, (Finset.mem_filter.mp hx).2⟩, hxr⟩
  have hij : Set.InjOn (fun x : ℕ => (x : ZMod a)) (↑L : Set ℕ) := by
    intro x hx y hy hxy
    have hxI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    have hyI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    have hc : x ≡ y [MOD a] := by
      simpa only [Nat.ModEq, ZMod.val_natCast] using congrArg ZMod.val hxy
    rcases lt_trichotomy x y with h | h | h
    · have hd : a ∣ y - x := (Nat.modEq_iff_dvd' h.le).mp hc
      have hhh := Nat.le_of_dvd (by omega : 0 < y - x) hd
      omega
    · exact h
    · have hd : a ∣ x - y := (Nat.modEq_iff_dvd' h.le).mp hc.symm
      have hhh := Nat.le_of_dvd (by omega : 0 < x - y) hd
      omega
  rw [heq, Finset.card_image_of_injOn hij]

/-- Removing one physical layer of width `a` removes precisely one point for
each currently occupied residue. Iterating gives the Apéry layer-count identity. -/
theorem closedPrefix_card_split (S : AddSubmonoid ℕ) {a E : ℕ}
    (ha0 : 0 < a) (ha : a ∈ S) (haE : a ≤ E) :
    (closedPrefix S E).card = (closedPrefix S (E - a)).card + (aperyPrefix S a E).card := by
  classical
  let L := (Finset.Ioc (E - a) E).filter (· ∈ S)
  have hdis : Disjoint (closedPrefix S (E - a)) L := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hy' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1
    omega
  have hpart : closedPrefix S E = closedPrefix S (E - a) ∪ L := by
    ext x
    simp only [closedPrefix, L, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hxE, hxS⟩
      rcases le_or_gt x (E - a) with hx | hx
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr ⟨⟨hx, hxE⟩, hxS⟩
    · rintro (⟨hx, hxS⟩ | ⟨⟨_, hxE⟩, hxS⟩)
      · exact ⟨hx.trans (Nat.sub_le _ _), hxS⟩
      · exact ⟨hxE, hxS⟩
  rw [hpart, Finset.card_union_of_disjoint hdis, aperyPrefix_card_eq_last S ha0 ha haE]

theorem aperyPrefix_card_eq_closedPrefix_of_lt (S : AddSubmonoid ℕ) {a E : ℕ}
    (hEa : E < a) :
    (aperyPrefix S a E).card = (closedPrefix S E).card := by
  classical
  change ((closedPrefix S E).image (fun x : ℕ => (x : ZMod a))).card = (closedPrefix S E).card
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
  simpa only [ZMod.val_natCast_of_lt (hxE.trans_lt hEa),
    ZMod.val_natCast_of_lt (hyE.trans_lt hEa)] using congrArg ZMod.val hxy

/-- Explicit finite layer-count formula, including the base layer and zero. -/
theorem closedPrefix_card_eq_sum_apery (S : AddSubmonoid ℕ) {a e : ℕ}
    (ha : a ∈ S) (hea : e < a) (k : ℕ) :
    (closedPrefix S (e + k * a)).card =
      ∑ j ∈ Finset.range (k + 1), (aperyPrefix S a (e + j * a)).card := by
  induction k with
  | zero =>
      simpa using (aperyPrefix_card_eq_closedPrefix_of_lt S hea).symm
  | succ k ih =>
      have heq : e + (k + 1) * a = e + k * a + a := by
        rw [Nat.succ_mul, Nat.add_assoc]
      have hsub : e + (k + 1) * a - a = e + k * a := by omega
      have hle : a ≤ e + (k + 1) * a := by omega
      rw [closedPrefix_card_split S (by omega) ha hle, hsub, ih]
      exact (Finset.sum_range_succ (fun j => (aperyPrefix S a (e + j * a)).card) (k + 1)).symm

/-- Moving a threshold by `E-T` can expose at most that many new residues.
This is the integer estimate for passing a strict row budget to a closed
inequality at a moving limiting endpoint. -/
theorem aperyPrefix_card_le_add_capdiff (S : AddSubmonoid ℕ) (a E T : ℕ) :
    (aperyPrefix S a E).card ≤ (aperyPrefix S a T).card + (E - T) := by
  classical
  let U := (Finset.Ioc T E).image (fun x : ℕ => (x : ZMod a))
  have hU : aperyPrefix S a E \ aperyPrefix S a T ⊆ U := by
    intro r hr
    have hr' := Finset.mem_sdiff.mp hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr'.1
    have hxS := (Finset.mem_filter.mp hx).2
    have hxE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hxT : T < x := by
      by_contra! h
      apply hr'.2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩, hxS⟩, hxr⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_Ioc.mpr ⟨hxT, hxE⟩, hxr⟩
  have hUcard : U.card ≤ E - T := Finset.card_image_le.trans_eq (Nat.card_Ioc T E)
  have hab := Finset.card_le_card_sdiff_add_card (s := aperyPrefix S a E) (t := aperyPrefix S a T)
  have hdiff := (Finset.card_le_card hU).trans hUcard
  omega

end JSP000299
