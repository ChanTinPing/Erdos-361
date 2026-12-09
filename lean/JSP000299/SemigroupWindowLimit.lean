import JSP000299.AperyLimit

open Filter Topology
open scoped Classical

namespace JSP000299

/-- Split an actual semigroup prefix at a positive closed-window left
endpoint. The endpoint itself goes into the high window. -/
theorem closedPrefix_card_split_at (S : AddSubmonoid ℕ) {a b : ℕ} (ha : 0 < a)
    (hab : a ≤ b) :
    (closedPrefix S b).card =
      (closedPrefix S (a-1)).card + ((Finset.Icc a b).filter (· ∈ S)).card := by
  classical
  have hdis : Disjoint (closedPrefix S (a-1)) ((Finset.Icc a b).filter (· ∈ S)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    omega
  have hpart : closedPrefix S b =
      closedPrefix S (a-1) ∪ ((Finset.Icc a b).filter (· ∈ S)) := by
    ext x
    simp only [closedPrefix, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hxB, hxS⟩
      by_cases hxa : a ≤ x
      · exact Or.inr ⟨⟨hxa,hxB⟩,hxS⟩
      · exact Or.inl ⟨by omega,hxS⟩
    · rintro (⟨hx,hxS⟩ | ⟨⟨_,hx⟩,hxS⟩)
      · exact ⟨by omega,hxS⟩
      · exact ⟨hx,hxS⟩
  rw [hpart, Finset.card_union_of_disjoint hdis]

/-- The mass of an actual finite closed source window converges to the
difference of the limiting physical prefixes. Both moving endpoints are
allowed, including equality in their real limits. -/
theorem tendsto_semigroup_closedWindow_of_prefixLimit
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (a b : ℕ → ℕ) {A B : ℝ}
    (hapos : ∀ᶠ i in atTop, 0 < a i) (hab : ∀ᶠ i in atTop, a i ≤ b i)
    (hA : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i : ℝ)/scale i) atTop (𝓝 B)) :
    Tendsto (fun i => (((Finset.Icc (a i) (b i)).filter (· ∈ S i)).card : ℝ)/scale i)
      atTop (𝓝 (F B-F A)) := by
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp.scaleTop
  have hA' : Tendsto (fun i => ((a i-1 : ℕ) : ℝ)/scale i) atTop (𝓝 A) := by
    have H := hA.sub hinv
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hapos] with i hi
    rw [Nat.cast_sub (show 1 ≤ a i by omega), Nat.cast_one, sub_div]
  have hUpper := hp.moving b B hB
  have hLower := hp.moving (fun i => a i-1) A hA'
  apply (hUpper.sub hLower).congr'
  filter_upwards [hapos,hab] with i hi hij
  rw [closedPrefix_card_split_at (S i) hi hij, Nat.cast_add, add_div]
  ring

end JSP000299
