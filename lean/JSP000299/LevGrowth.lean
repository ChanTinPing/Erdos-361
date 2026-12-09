import JSP000299.LevThickCoset
import JSP000299.KneserExpanded
import JSP000299.LevGrowthBase
import JSP000299.LevGeneration

open scoped Pointwise

namespace JSP000299

theorem addFolds_eq_rowSum_replicate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (k : ℕ) : addFolds B k = rowSum (List.replicate k B) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [addFolds_succ, List.replicate_succ, rowSum, ih]

private theorem lev_expanded_kneser {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (h0 : (0 : G) ∈ B) (k : ℕ) (U : Finset G)
    (hU : U = addFolds B (k + 1)) :
    (k + 1) * (B + U.addStab).card ≤ U.card + k * U.addStab.card := by
  have h := row_expanded_card_sum_le (List.replicate (k + 1) B)
    (fun s hs => by rwa [(List.eq_of_mem_replicate hs)])
    (by simp)
  rw [← addFolds_eq_rowSum_replicate, ← hU] at h
  simpa only [List.map_replicate, List.sum_replicate_nat, List.length_replicate,
    Nat.add_sub_cancel] using h

/-- Lev's one-step growth theorem for normalized finite sets of integers.
All cardinalities count repeat-allowed folds. The dense and sparse cases use
the same period shift; the sparse case counts one whole newly occupied coset. -/
theorem lev_normalized_addFolds_growth (A : Finset ℕ) {l : ℕ} (hl0 : 0 < l)
    (hA : A ⊆ Finset.Icc 0 l) (h0 : 0 ∈ A) (hl : l ∈ A) (hgcd : A.gcd id = 1) (k : ℕ) :
    (addFolds A k).card + min l ((k + 1) * (A.card - 2) + 1) ≤ (addFolds A (k + 1)).card := by
  classical
  letI : NeZero l := ⟨hl0.ne'⟩
  let f := Nat.castAddMonoidHom (ZMod l)
  let P := addFolds A k
  let Q := addFolds A (k + 1)
  let D := Q \ P
  let B := A.image f
  let V := P.image f
  let U := Q.image f
  let Hf := U.addStab
  let H : AddSubgroup (ZMod l) := AddAction.stabilizer (ZMod l) (U : Set (ZMod l))
  have h0B : (0 : ZMod l) ∈ B := Finset.mem_image.mpr ⟨0, h0, by simp [f]⟩
  have hPQ : P ⊆ Q := by
    intro x hx
    exact Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add x⟩
  have hshift : ∀ x ∈ P, x + l ∈ Q := by
    intro x hx
    exact Finset.mem_add.mpr ⟨l, hl, x, hx, Nat.add_comm l x⟩
  have hV : V = addFolds B k := cast_image_addFolds A k
  have hU : U = addFolds B (k + 1) := cast_image_addFolds A (k + 1)
  have hUV : U = B + V := by rw [hU, hV, addFolds_succ]
  have hV0 : (0 : ZMod l) ∈ V := hV ▸ zero_mem_addFolds h0B k
  have hU0 : (0 : ZMod l) ∈ U := hU ▸ zero_mem_addFolds h0B (k + 1)
  have hUn : U.Nonempty := ⟨0, hU0⟩
  have hH : ∀ x, x ∈ Hf ↔ x ∈ H := by
    intro x; change x ∈ (↑U.addStab : Set (ZMod l)) ↔ x ∈ H; rw [Finset.coe_addStab hUn]; rfl
  have hH0 : (0 : ZMod l) ∈ Hf := (hH _).mpr H.zero_mem
  have hDU : D.image f = U := cast_image_sdiff_eq_of_period_shift P Q hl0 hshift
  have hDcard := Finset.card_sdiff_add_card_eq_card hPQ
  change D.card + P.card = Q.card at hDcard
  have hBcard : B.card = A.card - 1 := card_cast_image_of_normalized A hl0 hA h0 hl
  have hAcard : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨0, h0, l, hl, by omega⟩
  have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, h0B⟩
  have hgoal : min l ((k + 1) * (A.card - 2) + 1) ≤ D.card := by
    by_cases hfull : U = Finset.univ
    · have h := Finset.card_image_le (s := D) (f := f)
      rw [hDU, hfull, Finset.card_univ, ZMod.card] at h
      exact (min_le_left _ _).trans h
    · have hVH : V + Hf ⊆ U := by
        calc
          V + Hf ⊆ U + Hf := Finset.add_subset_add (Finset.image_subset_image hPQ) Finset.Subset.rfl
          _ = U := Finset.add_addStab U
      have hneq : ¬ U ⊆ V + Hf := by
        intro hsub
        have hEQ := Finset.Subset.antisymm hsub hVH
        have hBU : B + U = U := calc
          B + U = B + (V + Hf) := congrArg (B + ·) hEQ
          _ = (B + V) + Hf := (add_assoc B V Hf).symm
          _ = U + Hf := congrArg (· + Hf) hUV.symm
          _ = U := Finset.add_addStab U
        have hbu : B + U ⊆ U := by rw [hBU]
        have hbhf : B ⊆ Hf := (Finset.add_subset_right_iff hUn).mp hbu
        have htop : H = ⊤ := le_subgroup_of_cast_members_eq_top H A hgcd
          (fun x hx => (hH _).mp (hbhf (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
        apply hfull
        ext x
        simp only [Finset.mem_univ, iff_true]
        have hxh : x ∈ Hf := (hH _).mpr (by rw [htop]; trivial)
        have hfix := (Finset.mem_addStab' hUn).mp hxh hU0
        change x + 0 ∈ U at hfix
        simpa using hfix
      simp only [Finset.subset_iff, not_forall, Classical.not_imp] at hneq
      obtain ⟨q, hq, hqnew⟩ := hneq
      let C := finCoset Hf q
      let E := (B + Hf).card
      let d := B.card + Hf.card - (E + 1)
      have hsmall : ∀ b ∈ B, d + 1 ≤ (B ∩ finCoset Hf b).card := by
        intro b hb
        have hn : 1 ≤ (B ∩ finCoset Hf b).card := Finset.one_le_card.mpr
          ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_image.mpr ⟨0, hH0, add_zero b⟩⟩⟩
        have hbound := le_inter_coset_card B Hf hb hH0
        change B.card + Hf.card ≤ E + (B ∩ finCoset Hf b).card at hbound
        dsimp only [d]
        omega
      obtain ⟨W, hW, hmod, hc⟩ :=
        thick_sum_fibre f A H Hf hH d hsmall (k + 1) q (hU ▸ hq)
      have hbig : W ⊆ D.filter (fun x => f x ∈ C) := by
        intro x hx
        have hxQ : x ∈ Q := hW hx
        have hxC : f x ∈ C := hmod x hx
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨hxQ, ?_⟩, hxC⟩
        intro hxP
        apply hqnew
        have hpos := (mem_finCoset hH).mp hxC
        have hneg : q - f x ∈ H := by simpa only [neg_sub] using H.neg_mem hpos
        exact Finset.mem_add.mpr ⟨f x, Finset.mem_image.mpr ⟨x, hxP, rfl⟩,
          q - f x, (hH _).mpr hneg, by abel⟩
      have hblock := card_add_residue_block_ge D f C
      rw [hDU, show C.card = Hf.card from finCoset_card Hf q] at hblock
      have hh3 := Finset.card_le_card hbig
      have hh2 := lev_expanded_kneser B h0B k U hU
      change (k + 1) * E ≤ U.card + k * Hf.card at hh2
      have hd : B.card + Hf.card ≤ E + 1 + d := by dsimp only [d]; omega
      have hh1 := Nat.mul_le_mul_left (k + 1) hd
      simp only [Nat.mul_add, Nat.mul_one] at hh1
      have hnH : (k + 1) * Hf.card = k * Hf.card + Hf.card := Nat.succ_mul _ _
      rw [hnH] at hh1
      have hmul : (k + 1) * (B.card - 1) + (k + 1) = (k + 1) * B.card := calc
        _ = (k + 1) * ((B.card - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel hBpos]
      have hbform : B.card - 1 = A.card - 2 := by omega
      rw [hbform] at hmul
      exact (min_le_right _ _).trans (by omega)
  change P.card + min l ((k + 1) * (A.card - 2) + 1) ≤ Q.card
  omega

end JSP000299
