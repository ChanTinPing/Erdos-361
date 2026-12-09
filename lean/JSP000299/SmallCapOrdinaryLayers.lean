import JSP000299.SmallCapTruncation
import Mathlib.Tactic.FieldSimp

namespace JSP000299
open Certificates

private theorem crossing_scaling_budget (m T : ℕ) (hm : 5 ≤ m) (hT : T ≤ m+2) :
    (T : ℝ)*((m : ℝ)+2)/2 ≤ (m : ℝ)*((m : ℝ)+1) := by
  have hm' : 5 ≤ (m : ℝ) := by exact_mod_cast hm
  have hT' : (T : ℝ) ≤ (m : ℝ)+2 := by exact_mod_cast hT
  have ht := mul_le_mul_of_nonneg_right hT' (show 0 ≤ (m : ℝ)+2 by linarith)
  have hmprod := mul_nonneg (show 0 ≤ (m : ℝ)-5 by linarith) (show 0 ≤ (m : ℝ)+3 by linarith)
  nlinarith only [ht,hmprod]

private theorem lowLayerIdx (m L : ℕ) (hm : 5 ≤ m) (hL : 2 ≤ L) (h : 7 ≤ m ∨ 3 ≤ L) :
    L+(L+1) ≤ (m+1)*(L-1)/2+1 := by
  rcases h with hm7 | hL3
  · have hp := Nat.mul_le_mul_right (L-1) (show 8 ≤ m+1 by omega)
    omega
  · have hp := Nat.mul_le_mul_right (L-1) (show 6 ≤ m+1 by omega)
    omega

private theorem highLayerIdx (m L : ℕ) (hm : 5 ≤ m) (hL : 2 ≤ L)
    (h : 8 ≤ m ∨ (6 ≤ m ∧ 3 ≤ L) ∨ 5 ≤ L) :
    L+2*L ≤ (m+2)*(L-1)/2+1 := by
  rcases h with hm8 | ⟨hm6,hL3⟩ | hL5
  · have hp := Nat.mul_le_mul_right (L-1) (show 10 ≤ m+2 by omega)
    omega
  · have hp := Nat.mul_le_mul_right (L-1) (show 8 ≤ m+2 by omega)
    omega
  · have hp := Nat.mul_le_mul_right (L-1) (show 7 ≤ m+2 by omega)
    omega

private theorem truncated_budget_closes {u c N a d T : ℝ}
    (hT : 0 < T) (hL : u*a ≤ T) (hC : c*T+u*a ≤ T+N+d*a) :
    u*a/T + max 0 (c-(N+d*a)/T) ≤ 1 := by
  rcases le_total (c-(N+d*a)/T) 0 with h|h
  · rw [max_eq_left h, add_zero]
    exact (div_le_iff₀ hT).mpr (by simpa only [one_mul] using hL)
  · rw [max_eq_right h]
    calc
      u*a/T+(c-(N+d*a)/T) = (u*a+c*T-(N+d*a))/T := by field_simp; ring
      _ ≤ 1 := (div_le_iff₀ hT).mpr (by linarith only [hC])

/-- The whole ordinary-layer range of the crossing at c=(m+2)/(m(m+1)).
Positions and masses are scaled by n/(m(m+1)). The theorem includes every
ordinary layer for m≥8, and the general pieces of m=5,6,7. All exceptional
layers are stated explicitly, not hidden in the row construction. -/
theorem smallCrossing_ordinary_layers
    (F : ℝ → ℝ) (m L : ℕ) (a : ℝ) (hm : 5 ≤ m) (hL : 2 ≤ L)
    (hord : 8 ≤ m ∨ (6 ≤ m ∧ 3 ≤ L) ∨ 5 ≤ L)
    (ha : TrueAperyModulus F ((m : ℝ)*((m : ℝ)+1)) a)
    (hzero : ∀ t ≤ a, F t=0)
    (hunit : ∀ s t : ℝ, s ≤ t → F t-F s ≤ t-s)
    (hlow : (L : ℝ)*a ≤ (m : ℝ)+2) (hhi : (m : ℝ)+2 ≤ ((L : ℝ)+1)*a) :
    F ((m : ℝ)+2) ≤ 1 := by
  let M : ℝ := m
  let C := M+2
  let N := M*(M+1)
  have ha0 := ha.positive
  have hm0 : 0 ≤ M := by positivity
  by_cases hcut : (L : ℝ)*a ≤ M+1
  · let T := m+1
    let J := T*(L-1)/2
    let d : ℝ := (J : ℝ)+1
    have hgeneral : 7 ≤ m ∨ 3 ≤ L := by
      rcases hord with h | h | h <;> omega
    have hj := lowLayerIdx m L hm hL hgeneral
    have hj' : (L : ℝ)+((L : ℝ)+1) ≤ d := by
      dsimp only [d]
      exact_mod_cast hj
    have hw := mul_le_mul_of_nonneg_right hj' ha0.le
    have hsz : C*(M+1)+(L : ℝ)*a ≤ (M+1)+N+d*a := by
      dsimp only [C,N,M] at *
      nlinarith only [hw,hhi]
    have hth : (T : ℝ)*C/2 ≤ N := crossing_scaling_budget m T hm (by dsimp [T]; omega)
    have hcap := balanced_truncated_prefix_bound F N a C T L (by dsimp [T]; omega)
      (by omega) ha hzero hunit hlow hhi hth
    have HT : (T : ℝ)=M+1 := by simp [T,M]
    rw [HT] at hcap
    exact hcap.trans (truncated_budget_closes (show 0<M+1 by linarith) hcut hsz)
  · let T := m+2
    let J := T*(L-1)/2
    let d : ℝ := (J : ℝ)+1
    have hj := highLayerIdx m L hm hL hord
    have hj' : (L : ℝ)+2*(L : ℝ) ≤ d := by
      dsimp only [d]
      exact_mod_cast hj
    have hw := mul_le_mul_of_nonneg_right hj' ha0.le
    have hsz : C*(M+2)+(L : ℝ)*a ≤ (M+2)+N+d*a := by
      dsimp only [C,N,M] at *
      nlinarith only [hw,hcut]
    have hth : (T : ℝ)*C/2 ≤ N := crossing_scaling_budget m T hm (by dsimp [T]; omega)
    have hcap := balanced_truncated_prefix_bound F N a C T L (by dsimp [T]; omega)
      (by omega) ha hzero hunit hlow hhi hth
    have HT : (T : ℝ)=M+2 := by simp [T,M]
    rw [HT] at hcap
    exact hcap.trans (truncated_budget_closes (show 0<M+2 by linarith) hlow hsz)

end JSP000299
