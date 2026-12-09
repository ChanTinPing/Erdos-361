import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace JSP000299

/-- Every residue in the enlarged sumset admits a newly added representative.
For an old residue, shift the largest old representative by one full period. -/
theorem cast_image_sdiff_eq_of_period_shift (P Q : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hshift : ∀ x ∈ P, x + m ∈ Q) :
    (Q \ P).image (fun x : ℕ => (x : ZMod m)) =
      Q.image (fun x : ℕ => (x : ZMod m)) := by
  classical
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image Finset.sdiff_subset
  · intro r hr
    obtain ⟨x, hxQ, hxr⟩ := Finset.mem_image.mp hr
    by_cases hxP : x ∈ P
    · let fibre := P.filter (fun y : ℕ => (y : ZMod m) = r)
      have hfn : fibre.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxP, hxr⟩⟩
      let z := fibre.max' hfn
      have hzF : z ∈ fibre := Finset.max'_mem _ _
      have hzP := (Finset.mem_filter.mp hzF).1
      have hzr := (Finset.mem_filter.mp hzF).2
      have hshiftMod : ((z + m : ℕ) : ZMod m) = r := by simp [hzr]
      have hnew : z + m ∉ P := by
        intro hneg
        have hfneg : z + m ∈ fibre := Finset.mem_filter.mpr ⟨hneg, hshiftMod⟩
        have hh : z + m ≤ z := Finset.le_max' fibre _ hfneg
        omega
      exact Finset.mem_image.mpr ⟨z + m, Finset.mem_sdiff.mpr ⟨hshift z hzP, hnew⟩, hshiftMod⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxQ, hxP⟩, hxr⟩

/-- The explicit part of Lev's growth argument that costs one new integer
for every occupied residue of the enlarged sumset. -/
theorem card_image_add_card_le_of_period_shift (P Q : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hPQ : P ⊆ Q) (hshift : ∀ x ∈ P, x + m ∈ Q) :
    (Q.image (fun x : ℕ => (x : ZMod m))).card + P.card ≤ Q.card := by
  have hr := cast_image_sdiff_eq_of_period_shift P Q hm hshift
  have hnew : (Q.image (fun x : ℕ => (x : ZMod m))).card ≤ (Q \ P).card :=
    hr ▸ Finset.card_image_le
  have heq := Finset.card_sdiff_add_card_eq_card hPQ
  omega

/-- Count an occupied residue class by its whole fibre instead of just one
point. The correction uses one chosen thick residue block; the other occupied
residues can continue to contribute only one point each. -/
theorem card_add_residue_block_ge {α β : Type*} [DecidableEq β] (D : Finset α)
    (f : α → β) (C : Finset β) :
    (D.image f).card + (D.filter (fun x => f x ∈ C)).card ≤ D.card + C.card := by
  let R := D.image f
  let P := D.filter (fun x => f x ∈ C)
  let Q := D.filter (fun x => f x ∉ C)
  have hQim : Q.image f = R \ C := by
    ext r
    constructor
    · intro hr
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
      obtain ⟨hxD, hxC⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hxD, hxr⟩, hxr ▸ hxC⟩
    · intro hr
      have ⟨hrR, hrC⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨x, hxD, hxr⟩ := Finset.mem_image.mp hrR
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxD, hxr.symm ▸ hrC⟩, hxr⟩
  have hQ : (R \ C).card ≤ Q.card := hQim ▸ Finset.card_image_le
  have hRest := Finset.card_le_card_sdiff_add_card (s := R) (t := C)
  have hpart : P.card + Q.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (fun x => f x ∈ C)
  change R.card + P.card ≤ D.card + C.card
  omega

end JSP000299
