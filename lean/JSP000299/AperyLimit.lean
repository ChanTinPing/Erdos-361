import JSP000299.AperyBand
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.Basic

open Filter Topology

namespace JSP000299

/-- A moving-threshold limit of the genuine normalized prefix counts. This
convergence interface is separate from the compactness step producing a
profile subsequence. The one point at zero disappears in the limit. -/
structure RealizedPrefixLimit (S : ℕ → AddSubmonoid ℕ) (scale : ℕ → ℝ)
    (F : ℝ → ℝ) : Prop where
  scaleTop : Tendsto scale atTop atTop
  vanish : ∀ t ≤ 0, F t = 0
  continuous : Continuous F
  moving : ∀ (T : ℕ → ℕ) (t : ℝ),
    Tendsto (fun i => (T i : ℝ) / scale i) atTop (𝓝 t) →
    Tendsto (fun i => ((closedPrefix (S i) (T i)).card : ℝ) / scale i) atTop (𝓝 (F t))

/-- The small integer-rounding error vanishes under real normalization. -/
theorem tendsto_floor_mul_div (scale : ℕ → ℝ) (hs : Tendsto scale atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun i => (⌊t * scale i⌋₊ : ℝ) / scale i) atTop (𝓝 t) := by
  have hinv : Tendsto (fun i => 1 / scale i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hlo : Tendsto (fun i => t - 1 / scale i) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    apply (le_div_iff₀ hi).2
    have h := Nat.lt_floor_add_one (t * scale i)
    rw [sub_mul, div_mul_cancel₀ 1 hi.ne']
    linarith
  · filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    exact (div_le_iff₀ hi).2 (Nat.floor_le (mul_nonneg ht hi.le))

private theorem tendsto_nat_sub_div {scale : ℕ → ℝ} {T a : ℕ → ℕ} {t b : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hT : Tendsto (fun i => (T i : ℝ) / scale i) atTop (𝓝 t))
    (ha : Tendsto (fun i => (a i : ℝ) / scale i) atTop (𝓝 b)) :
    Tendsto (fun i => ((T i - a i : ℕ) : ℝ) / scale i) atTop (𝓝 (max 0 (t-b))) := by
  have h := (tendsto_const_nhds (x := (0 : ℝ))).max (hT.sub ha)
  apply h.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  by_cases hle : a i ≤ T i
  · rw [Nat.cast_sub hle, sub_div, max_eq_right]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hle) hi.le)
  · have hle' : T i ≤ a i := by omega
    rw [Nat.sub_eq_zero_of_le hle', Nat.cast_zero, zero_div, max_eq_left]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hle') hi.le)

theorem closedPrefix_card_zero (S : AddSubmonoid ℕ) : (closedPrefix S 0).card = 1 := by
  classical
  have h : closedPrefix S 0 = {0} := by
    ext x
    simp only [closedPrefix, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and,
      Nat.le_zero, Finset.mem_singleton]
    exact ⟨And.left, fun hx => ⟨hx, hx.symm ▸ S.zero_mem⟩⟩
  rw [h]
  simp

/-- Finite terminal Apéry cardinalities converge to physical window mass, even
when the limiting threshold meets or lies below the limiting modulus. -/
theorem tendsto_apery_of_prefixLimit {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ}
    {F : ℝ → ℝ} (hp : RealizedPrefixLimit S scale F) {T a : ℕ → ℕ} {t b : ℝ}
    (hT : Tendsto (fun i => (T i : ℝ) / scale i) atTop (𝓝 t))
    (hapos : ∀ᶠ i in atTop, 0 < a i) (hmem : ∀ᶠ i in atTop, a i ∈ S i)
    (ha : Tendsto (fun i => (a i : ℝ) / scale i) atTop (𝓝 b)) :
    Tendsto (fun i => ((aperyPrefix (S i) (a i) (T i)).card : ℝ) / scale i)
      atTop (𝓝 (F t - F (t-b))) := by
  have hC := hp.moving T t hT
  have hS := hp.moving (fun i => T i - a i) _ (tendsto_nat_sub_div hp.scaleTop hT ha)
  have hm : F (max 0 (t-b)) = F (t-b) := by
    by_cases hle : 0 ≤ t-b
    · rw [max_eq_right hle]
    · have hh : t-b ≤ 0 := by linarith
      rw [max_eq_left hh, hp.vanish _ le_rfl, hp.vanish _ hh]
  rw [hm] at hS
  let err : ℕ → ℝ := fun i => if T i < a i then 1 / scale i else 0
  have herr : Tendsto err atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun i => 1 / scale i)
    · filter_upwards [hp.scaleTop.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
      dsimp [err]
      split <;> positivity
    · filter_upwards [hp.scaleTop.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
      dsimp [err]
      split
      · exact le_rfl
      · positivity
    · simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hp.scaleTop
  have H := (hC.sub hS).add herr
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hapos, hmem] with i hiPos hiMem
  dsimp [err]
  by_cases hle : a i ≤ T i
  · rw [if_neg (not_lt.mpr hle), add_zero, closedPrefix_card_split (S i) hiPos hiMem hle,
      Nat.cast_add, add_div]
    ring
  · have hh : T i < a i := lt_of_not_ge hle
    rw [if_pos hh, Nat.sub_eq_zero_of_le hh.le, closedPrefix_card_zero, Nat.cast_one,
      aperyPrefix_card_eq_closedPrefix_of_lt (S i) hh]
    ring

end JSP000299
