import JSP000299.Certificates.OrdinaryLayer8
import JSP000299.Certificates.OrdinaryLayer9
import JSP000299.Certificates.OrdinaryLayer10
import JSP000299.Certificates.OrdinaryLayer11
import JSP000299.Certificates.OrdinaryLayer12
import JSP000299.Certificates.OrdinaryLayer13
import JSP000299.Certificates.OrdinaryLayer14
import JSP000299.Certificates.OrdinaryLayer15
import JSP000299.Certificates.OrdinaryLayer16
import JSP000299.Certificates.OrdinaryBridge
import Mathlib.Tactic.IntervalCases

open scoped BigOperators
namespace JSP000299.Certificates

/-- Complete ordinary 8–16 layer cap at 37/84, in units of 3n/28.
The physical layer count is supplied, and all 240 genuine adjacent cells
are checked at their precise closed endpoints. -/
theorem ordinaryLayers8to16 {L : ℕ} (hL : 8 ≤ L ∧ L ≤ 16)
    {β : ℝ} {z : ℕ → ℝ} (hlo : (37:ℝ)/(9*((L:ℝ)+1)) ≤ β)
    (hhi : β ≤ (37:ℝ)/(9*(L:ℝ))) (p : QuarterWindowFamily β z) :
    (∑ i : Fin L, z (4*i.val)) ≤ 1 := by
  rcases hL with ⟨hL₁,hL₂⟩
  have hn : 0 < L := by omega
  have hn' : (0:ℝ) < L := by exact_mod_cast hn
  have hb : 0≤β := by
    exact (div_nonneg (by norm_num) (by linarith only [hn'] : 0 ≤ 9*((L:ℝ)+1))).trans hlo
  have h' : β ≤ ((37:ℝ)/9) / (L:ℝ) := by rwa [div_div]
  have hcap : (L:ℝ) * β ≤ (37:ℝ)/9 := by
    rw [mul_comm]
    exact (le_div_iff₀ hn').mp h'
  have q := p.ordinary hb L hn hcap
  interval_cases L
  · apply ordinaryLayer8_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer9_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer10_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer11_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer12_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer13_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer14_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer15_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]
  · apply ordinaryLayer16_bound ?_ ?_ q
    · norm_num [Rat.cast_div] at hlo ⊢ <;> linarith only [hlo]
    · norm_num [Rat.cast_div] at hhi ⊢ <;> linarith only [hhi]

end JSP000299.Certificates
