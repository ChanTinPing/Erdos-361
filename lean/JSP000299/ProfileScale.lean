import JSP000299.AperyLimit
import Mathlib.Tactic.FieldSimp

open Filter Topology

namespace JSP000299

/-- Re-normalize a genuine profile by a positive change of scale. Both its
coordinate and its mass must be converted; e.g. scale 3n/28 turns the cap
37/84 into the physical coordinate 37/9 used by the central certificates. -/
theorem RealizedPrefixLimit.rescale {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (ρ : ℝ) (hρ : 0 < ρ) :
    RealizedPrefixLimit S (fun i => ρ * scale i) (fun t => F (ρ*t)/ρ) := by
  refine ⟨hp.scaleTop.const_mul_atTop hρ, ?_, ?_, ?_⟩
  · intro t ht
    rw [hp.vanish _ (mul_nonpos_of_nonneg_of_nonpos hρ.le ht), zero_div]
  · exact (hp.continuous.comp (continuous_const.mul continuous_id)).div_const ρ
  · intro T t hT
    have hTold : Tendsto (fun i => (T i : ℝ)/scale i) atTop (𝓝 (ρ*t)) := by
      apply (hT.const_mul ρ).congr'
      filter_upwards [hp.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi
      field_simp [hρ.ne',hi.ne'] <;> ring
    have hY := (hp.moving T (ρ*t) hTold).div_const ρ
    apply hY.congr'
    exact Eventually.of_forall (fun i => by
      simp only [div_div, mul_comm (scale i) ρ])

/-- Scalar target and generator limits transform contravariantly with scale. -/
theorem tendsto_div_rescaled_denominator {x scale : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (fun i => x i / scale i) atTop (𝓝 t)) (ρ : ℝ) :
    Tendsto (fun i => x i / (ρ * scale i)) atTop (𝓝 (t/ρ)) := by
  apply (h.div_const ρ).congr'
  exact Eventually.of_forall (fun i => by simp only [div_div, mul_comm (scale i) ρ])

end JSP000299
