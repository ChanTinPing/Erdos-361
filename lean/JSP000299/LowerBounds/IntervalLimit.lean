import JSP000299.IntervalConstruction

namespace JSP000299

/-- A semigroup with finite complement, obtained by adding every
integer above the target to the interval-generated monoid. -/
def cofiniteIntervalMonoid (n k : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x ∈ intervalMonoid n k ∨ n < x}
  zero_mem' := Or.inl (intervalMonoid n k).zero_mem
  add_mem' := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl ((intervalMonoid n k).add_mem ha hb)
      · exact Or.inr (hb.trans_le (by omega))
    · exact Or.inr (ha.trans_le (by omega))

theorem cofiniteIntervalMonoid_has_frobenius {n k : ℕ} (hn : 0 < n) :
    n ∉ cofiniteIntervalMonoid n k ∧ ∀ x > n, x ∈ cofiniteIntervalMonoid n k := by
  constructor
  · change ¬ (n ∈ intervalMonoid n k ∨ n < n)
    exact fun h => h.elim (target_not_mem_intervalMonoid hn) (lt_irrefl n)
  · intro x hx
    exact Or.inr hx

theorem mem_openGenerators_iff_real {n k x : ℕ} (hk : 0 < k) :
    x ∈ OpenGenerators n k ↔
      0 < x ∧ (n : ℝ) / ((k : ℝ) + 1) < (x : ℝ) ∧ (x : ℝ) < (n : ℝ) / (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  change (0 < x ∧ n < (k + 1) * x ∧ k * x < n) ↔ _
  rw [div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1), lt_div_iff₀ hkR]
  rw [mul_comm (x : ℝ) ((k : ℝ) + 1), mul_comm (x : ℝ) (k : ℝ)]
  norm_cast

private theorem extremum_le_cap (M n : ℕ) : extremum M n ≤ M := by
  classical
  apply Finset.sup_le
  intro A hA
  simp only [Erdos361.Statement.Avoiders, Finset.mem_filter, Finset.mem_powerset] at hA
  simpa using Finset.card_le_card hA.1

/-- The cap itself bounds every normalized extremal count. -/
theorem density_le_cap {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    density c n ≤ c := by
  by_cases hn : n = 0
  · simp [density, hn, hc]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [density, Erdos361.Statement.Fc]
  apply (div_le_iff₀ hnR).2
  exact (Nat.cast_le.mpr (extremum_le_cap _ _)).trans (Nat.floor_le (by positivity))

open Filter in
theorem le_liminf_density_of_eventually_lower {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, b - ε ≤ density c n) :
    b ≤ liminf (density c) atTop := by
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop (density_le_cap hc))
    (isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun n => by unfold density; positivity))).2
  intro y hy
  simpa only [sub_sub_cancel] using h (b - y) (sub_pos.mpr hy)

/-- The lower-limit direction at the last interior crossing in the same
definitions as the main formalization target. -/
theorem liminf_lower_at_37_84 : (3 : ℝ) / 28 ≤
    Filter.liminf (density (37 / 84)) Filter.atTop := by
  exact le_liminf_density_of_eventually_lower (by positivity)
    (fun _ hn => eventually_density_lower_at_37_84 hn)

end JSP000299
