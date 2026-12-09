import JSP000299.SmallCapIntervalBridge
import JSP000299.SmallCrossingThroughFive

open Filter Topology
namespace JSP000299
open Certificates

private theorem allSmallCrossing_profile_upper (m : ℕ) (hm : 5 ≤ m) :
    ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (smallCrossCap m) ≤ smallCrossValue m := by
  apply smallCrossing_profile_upper_from_realized m (by omega)
  intro S scale F p n a A hn hd ha hN hA
  by_cases h6 : 6 ≤ m
  · exact smallCrossing_realized_upper_m6 p n a m h6 hn hd ha hN hA
  have he : m=5 := by omega
  subst m
  norm_num at hN ⊢
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  exact smallCrossing_realized_upper_five_from_physical p n a hn hd ha hN hA
    (smallCrossing5_threeLayers_physical p n a A hn hd hA (ha.mono (fun _ H => H.2.1)) hN hz)
    (smallCrossing5_twoLayers_physical p n a A hn hd hA ha hN hz)

/-- Exact original liminf at all real caps 0 < c ≤ 1/4, with all infinitely
many bands covered and their reciprocal endpoints retained. -/
theorem liminf_density_to_one_quarter {c : ℝ} (hc : 0 < c) (hq : c ≤ 1/4) :
    Filter.liminf (density c) atTop = benchmark c := by
  by_cases he : c=1/4
  · subst c
    have H := liminf_density_of_small_cap_crossing_profile 5 (by decide) (c:=1/4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (allSmallCrossing_profile_upper 5 (by decide))
    have hCeil : ⌈(1:ℝ)/(1/4)⌉₊=4 := by norm_num
    rw [benchmark,if_neg (by norm_num),if_pos (by norm_num),lowerHalf,if_pos (by norm_num),hCeil]
    norm_num [smallCrossValue] at H ⊢
    exact H
  let m : ℕ := ⌈(1:ℝ)/c⌉₊
  let M : ℝ := m
  have hinv : 4 < (1:ℝ)/c := (lt_div_iff₀ hc).2 (by linarith only [lt_of_le_of_ne hq he])
  have htop : (1:ℝ)/c ≤ M := Nat.le_ceil _
  have hmR : 4 < (m:ℝ) := hinv.trans_le htop
  have hm : 5 ≤ m := by
    have HH : 4 < m := by exact_mod_cast hmR
    omega
  have hm1 : 1 ≤ m := by omega
  have hleft : M-1 < 1/c := by
    have H := (Nat.ceil_eq_iff (show m≠0 by omega)).mp (show ⌈(1:ℝ)/c⌉₊=m from rfl)
    rw [Nat.cast_sub hm1,Nat.cast_one] at H
    exact H.1
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M-1 := by linarith
  have h₁ : 1/M ≤ c := (div_le_iff₀ hM0).2 (by
    have h := (div_le_iff₀ hc).1 htop
    linarith only [h,mul_comm c M])
  have h₂ : c ≤ 1/(M-1) := (le_div_iff₀ hM1).2 (by
    have h := (lt_div_iff₀ hc).1 hleft
    linarith only [h,mul_comm c (M-1)])
  have hh := liminf_density_of_small_cap_crossing_profile m hm hc (by linarith)
    h₁ h₂ (allSmallCrossing_profile_upper m hm)
  rw [benchmark,if_neg (by linarith : ¬1 ≤ c),if_pos (by linarith : c ≤ 1/2),lowerHalf,if_pos hq]
  exact hh

end JSP000299
