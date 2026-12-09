import JSP000299.AperyLimit
import Mathlib.Topology.MetricSpace.Lipschitz

open Filter Topology

namespace JSP000299

/-- Rounded normalized physical prefix. Negative physical thresholds are
clamped to zero; this is one base point, whose normalized weight disappears. -/
noncomputable def scaledRoundedPrefix (S : ℕ → AddSubmonoid ℕ)
    (scale : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  ((closedPrefix (S i) ⌊(max 0 t) * scale i⌋₊).card : ℝ) / scale i

theorem closedPrefix_mono (S : AddSubmonoid ℕ) {u v : ℕ} (huv : u ≤ v) :
    closedPrefix S u ⊆ closedPrefix S v := by
  classical
  intro x hx
  obtain ⟨hxu, hxs⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hxu'⟩ := Finset.mem_Icc.mp hxu
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxu'.trans huv⟩, hxs⟩

theorem closedPrefix_card_le_add_difference (S : AddSubmonoid ℕ) (u v : ℕ) :
    (closedPrefix S u).card ≤ (closedPrefix S v).card + (u-v) := by
  classical
  have hsub : (closedPrefix S u \ closedPrefix S v) ⊆ Finset.Ioc v u := by
    intro x hx
    obtain ⟨hxU, hxV⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxU', hxS⟩ := Finset.mem_filter.mp hxU
    have hxu := (Finset.mem_Icc.mp hxU').2
    have hxv : v < x := by
      by_contra! hn
      exact hxV (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn⟩, hxS⟩)
    exact Finset.mem_Ioc.mpr ⟨hxv, hxu⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
  have hx := Finset.card_le_card_sdiff_add_card (s:=closedPrefix S u) (t:=closedPrefix S v)
  omega

theorem abs_closedPrefix_card_sub_le (S : AddSubmonoid ℕ) (u v : ℕ) :
    |((closedPrefix S u).card : ℝ) - ((closedPrefix S v).card : ℝ)| ≤
      |(u : ℝ)-(v : ℝ)| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm ((closedPrefix S u).card : ℝ), abs_sub_comm (u : ℝ)]
    exact this v u (by omega)
  have hc := Finset.card_le_card (closedPrefix_mono S huv)
  have hd := closedPrefix_card_le_add_difference S u v
  have hc' : ((closedPrefix S v).card : ℝ) ≤ ((closedPrefix S u).card : ℝ) := by exact_mod_cast hc
  have huv' : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast huv
  rw [abs_of_nonneg (sub_nonneg.mpr hc'), abs_of_nonneg (sub_nonneg.mpr huv')]
  have he : ((closedPrefix S u).card : ℝ) ≤
      ((closedPrefix S v).card : ℝ) + ((u-v : ℕ) : ℝ) := by exact_mod_cast hd
  rw [Nat.cast_sub huv] at he
  linarith

theorem scaled_prefix_abs_difference (S : AddSubmonoid ℕ) (u v : ℕ) (s : ℝ) (hs : 0 < s) :
    |((closedPrefix S u).card : ℝ) / s - ((closedPrefix S v).card : ℝ) / s| ≤
      |(u : ℝ)/s - (v : ℝ)/s| := by
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_closedPrefix_card_sub_le S u v) hs.le

theorem abs_max0_sub_le (t u : ℝ) : |max 0 t - max 0 u| ≤ |t-u| := by
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 u with hu | hu
  · rw [max_eq_right ht, max_eq_right hu]
  · rw [max_eq_right ht, max_eq_left hu, sub_zero, abs_of_nonneg ht,
      abs_of_nonneg (by linarith : 0 ≤ t-u)]
    linarith
  · rw [max_eq_left ht, max_eq_right hu, zero_sub, abs_neg, abs_of_nonneg hu,
      abs_of_nonpos (by linarith : t-u ≤ 0)]
    linarith
  · simp [max_eq_left ht, max_eq_left hu]

/-- Pointwise convergence of actual rounded prefixes suffices for the
moving-threshold profile required in the finite-to-limit Apéry bridge.
The limiting profile is automatically continuous and zero to the left. -/
theorem realizedPrefixLimit_of_pointwise {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ}
    {F : ℝ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hpoint : ∀ t : ℝ, Tendsto (fun i => scaledRoundedPrefix S scale i t) atTop (𝓝 (F t))) :
    RealizedPrefixLimit S scale F := by
  let T (i : ℕ) (t : ℝ) : ℕ := ⌊(max 0 t) * scale i⌋₊
  have hpos := hscale.eventually (eventually_gt_atTop (0 : ℝ))
  have hT (t : ℝ) : Tendsto (fun i => (T i t : ℝ)/scale i) atTop (𝓝 (max 0 t)) :=
    tendsto_floor_mul_div scale hscale _ (le_max_left _ _)
  have hL (t u : ℝ) : |F t-F u| ≤ |t-u| := by
    have hLHS := ((hpoint t).sub (hpoint u)).abs
    have hRHS := ((hT t).sub (hT u)).abs
    have hab : |F t-F u| ≤ |max 0 t-max 0 u| := by
      apply le_of_tendsto_of_tendsto hLHS hRHS
      exact hpos.mono (fun i hi => scaled_prefix_abs_difference (S i) (T i t) (T i u) (scale i) hi)
    exact hab.trans (abs_max0_sub_le t u)
  have hLip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul (fun t u => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hL t u)
  have hvanish (t : ℝ) (ht : t ≤ 0) : F t = 0 := by
    have hzero : Tendsto (fun i => scaledRoundedPrefix S scale i t) atTop (𝓝 0) := by
      have heq (i : ℕ) : scaledRoundedPrefix S scale i t = 1/scale i := by
        simp only [scaledRoundedPrefix, max_eq_left ht, zero_mul, Nat.floor_zero,
          closedPrefix_card_zero, Nat.cast_one]
      simpa only [heq, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hscale
    exact tendsto_nhds_unique (hpoint t) hzero
  refine ⟨hscale, hvanish, hLip.continuous, ?_⟩
  intro U u hu
  have hu0 : 0 ≤ u := ge_of_tendsto hu (hpos.mono (fun i hi => by positivity))
  have hu' : Tendsto (fun i => (T i u : ℝ)/scale i) atTop (𝓝 u) := by
    simpa only [max_eq_right hu0] using hT u
  let err := fun i =>
    ((closedPrefix (S i) (U i)).card : ℝ)/scale i - scaledRoundedPrefix S scale i u
  let cost := fun i => |(U i : ℝ)/scale i - (T i u : ℝ)/scale i|
  have hcost : Tendsto cost atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hu.sub hu').abs
  have hbound : ∀ᶠ i in atTop, |err i| ≤ cost i := by
    exact hpos.mono (fun i hi => scaled_prefix_abs_difference (S i) (U i) (T i u) (scale i) hi)
  have hlow : Tendsto (fun i => -cost i) atTop (𝓝 0) := by
    simpa only [neg_zero] using hcost.neg
  have herr : Tendsto err atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hcost
      (hbound.mono (fun i hi => (abs_le.mp hi).1))
      (hbound.mono (fun i hi => (abs_le.mp hi).2))
  have hsum := herr.add (hpoint u)
  rw [zero_add] at hsum
  apply hsum.congr'
  exact Eventually.of_forall (fun i => by dsimp [err]; ring)

end JSP000299
