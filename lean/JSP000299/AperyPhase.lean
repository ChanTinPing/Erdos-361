import JSP000299.AperyBand

namespace JSP000299

theorem aperyPrefix_mono (S : AddSubmonoid ℕ) (a : ℕ) : Monotone (aperyPrefix S a) := by
  classical
  intro T U hTU
  apply Finset.image_subset_image
  intro x hx
  obtain ⟨hxI, hxS⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hxI).2.trans hTU⟩, hxS⟩

/-- All aligned windows of length at most `a) share the same residue arc.
The sum of their *new* residue counts is at most the length of that single arc:
a residue's first appearance cannot lie in two separated physical windows. -/
theorem apery_aligned_window_joint_bound (S : AddSubmonoid ℕ) (a E d : ℕ)
    (J : Finset ℕ) (hd : d ≤ a) (hJ : ∀ j ∈ J, j * a + d ≤ E) :
    (∑ j ∈ J, (aperyPrefix S a (E - j*a) \ aperyPrefix S a (E - j*a - d)).card) ≤ d := by
  classical
  let W (j : ℕ) := aperyPrefix S a (E - j*a) \ aperyPrefix S a (E - j*a - d)
  let R := (Finset.Ioc (E - d) E).image (fun x : ℕ => (x : ZMod a))
  have hwindow : ∀ j ∈ J, W j ⊆ R := by
    intro j hj r hr
    have hjE := hJ j hj
    have hr' := Finset.mem_sdiff.mp hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr'.1
    have hxS := (Finset.mem_filter.mp hx).2
    have hxE := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hxLo : E - j*a - d < x := by
      by_contra! h
      apply hr'.2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩, hxS⟩, hxr⟩
    have hxR : x + j*a ∈ Finset.Ioc (E - d) E := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨x + j*a, hxR, by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hxr]⟩
  have hbefore : ∀ j ∈ J, ∀ k ∈ J, j < k → Disjoint (W j) (W k) := by
    intro j hj k hk hlt
    have hjE := hJ j hj
    have hkE := hJ k hk
    have hMul : j*a + a ≤ k*a := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right a (Nat.succ_le_of_lt hlt)
    have hLT : E - k*a ≤ E - j*a - d := by omega
    apply Finset.disjoint_left.mpr
    intro r hrj hrk
    exact (Finset.mem_sdiff.mp hrj).2
      (aperyPrefix_mono S a hLT (Finset.mem_sdiff.mp hrk).1)
  have hdis : (↑J : Set ℕ).PairwiseDisjoint W := by
    intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hbefore j hj k hk h
    · exact (hbefore k hk j hj h).symm
  have hsub : J.biUnion W ⊆ R := by
    intro r hr
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hr
    exact hwindow j hj h
  have hR : R.card ≤ d := by
    have hcard : R.card ≤ (Finset.Ioc (E-d) E).card := Finset.card_image_le
    exact hcard.trans (by rw [Nat.card_Ioc]; omega)
  have hcount := (Finset.card_le_card hsub).trans hR
  rw [Finset.card_biUnion hdis] at hcount
  simpa only [W] using hcount

end JSP000299
