import JSP000299.Reduction
import JSP000299.Upstream.RothCore

open JSP000299.UpstreamRoth

namespace JSP000299

theorem mem_closure_iff_hfold (G : Finset ℕ) (t : ℕ) :
    t ∈ AddSubmonoid.closure (↑G : Set ℕ) ↔ ∃ h : ℕ, hfold G h t := by
  constructor
  · intro ht
    refine AddSubmonoid.closure_induction (motive := fun x _ => ∃ h, hfold G h x) ?_ ?_ ?_ ht
    · intro x hx
      exact ⟨1, hfold_cons hx (hfold_zero G)⟩
    · exact ⟨0, hfold_zero G⟩
    · rintro a b _ _ ⟨ha, hsumA⟩ ⟨hb, hsumB⟩
      exact ⟨ha + hb, hfold_add hsumA hsumB⟩
  · rintro ⟨h, f, hf, rfl⟩
    exact (AddSubmonoid.closure (↑G : Set ℕ)).sum_mem
      (fun i _ => AddSubmonoid.subset_closure (hf i))

/-- A distinct-subset avoider has a large subset whose generated monoid still
omits the target. Here the explicit error uses the existing Roth-core deletion bound;
the choice of a large fixed `m` is independent of `M`. -/
theorem large_repeat_avoiding_core (n M m : ℕ) (hn : 0 < n) (hM : M ≤ n)
    (hm : 1 ≤ m) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hav : Erdos361.Statement.Avoids A n) :
    ∃ G : Finset ℕ, G ⊆ A ∧ n ∉ AddSubmonoid.closure (↑G : Set ℕ) ∧
      A.card ≤ G.card + n / (m + 1) + (36 * m + 2) * rothNumberNat (n + 1) := by
  classical
  let bad := A.filter (fun a => (apPairs A a).card ≤ m)
  let t := n / (m + 1)
  let G := A \ (bad ∪ Finset.Icc 1 t)
  have hGC : G ⊆ A := Finset.sdiff_subset
  have hAn : A ⊆ Finset.Icc 1 n := by
    intro a ha
    have hs := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨hs.1, hs.2.trans hM⟩
  have hbad : bad.card ≤ (36 * m + 2) * rothNumberNat (n + 1) :=
    roth_core_split n A hAn m hm
  have hbound : ∀ g ∈ G, t + 1 ≤ g := by
    intro g hg
    have h1 := (Finset.mem_Icc.mp (hA (hGC hg))).1
    by_contra! h
    have hI : g ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨h1, by omega⟩
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_right _ hI)
  have hcore : GoodCoreM A G m := by
    refine ⟨hGC, fun g hg => ?_⟩
    by_contra! h
    have hb : g ∈ bad := Finset.mem_filter.mpr ⟨hGC hg, h.le⟩
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_left _ hb)
  refine ⟨G, hGC, ?_, ?_⟩
  · intro ht
    obtain ⟨h, hrep⟩ := (mem_closure_iff_hfold G n).mp ht
    obtain ⟨f, hf, hsum⟩ := hrep
    have hfloor : n < (t + 1) * (m + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mp (by dsimp [t]; omega)
    have htotal : h * (t + 1) ≤ n := by
      calc
        h * (t + 1) = ∑ _ : Fin h, (t + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin h, f i := Finset.sum_le_sum (fun i _ => hbound (f i) (hf i))
        _ = n := hsum
    have hh : h ≤ m := by
      by_contra! hgt
      have hle := Nat.mul_le_mul_left (t + 1) (show m + 1 ≤ h by omega)
      rw [Nat.mul_comm (t + 1) h] at hle
      omega
    obtain ⟨B, hBA, hB, hBn⟩ := goodcoreM_distinctify A G m hcore hh hn ⟨f, hf, hsum⟩
    exact hB.ne_empty (hav B hBA hBn)
  · have htotal : A.card ≤ G.card + (bad ∪ Finset.Icc 1 t).card :=
      Finset.card_le_card_sdiff_add_card
    have hu := Finset.card_union_le bad (Finset.Icc 1 t)
    have hc : (Finset.Icc 1 t).card = t := by simp
    omega

end JSP000299
