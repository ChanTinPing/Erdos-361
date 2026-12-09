import JSP000299.BalancedLayers
import JSP000299.Certificates.CentralRules
import Mathlib.Tactic.Linarith

namespace JSP000299
open Certificates

private theorem threshold_list_sum (js : List ℕ) (c a : ℝ) :
    (js.map (fun j : ℕ => c-(j : ℝ)*a)).sum =
      (js.length : ℝ)*c-(js.sum : ℝ)*a := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem apery_telescope (F : ℝ → ℝ) (a c : ℝ) (L : ℕ) :
    (∑ i ∈ Finset.range L, aperyMass F a (c-(i : ℝ)*a)) =
      F c - F (c-(L : ℝ)*a) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, aperyMass, Nat.cast_succ]
    have h : c-(L : ℝ)*a-a = c-((L : ℝ)+1)*a := by ring
    rw [h]
    ring

/-- The real balanced-truncation estimate used throughout the infinite
small-cap crossing family. A closed physical budget needs no rounding loss.
The zero prefix below a is exactly the least-positive-element hypothesis
after passing to a genuine semigroup profile. -/
theorem balanced_truncated_prefix_bound
    (F : ℝ → ℝ) (N a c : ℝ) (T L : ℕ) (hT : 2 ≤ T) (hL : 1 ≤ L)
    (ha : TrueAperyModulus F N a) (hzero : ∀ t ≤ a, F t=0)
    (hunit : ∀ s t : ℝ, s ≤ t → F t-F s ≤ t-s)
    (hlow : (L : ℝ)*a ≤ c) (hhi : c ≤ ((L : ℝ)+1)*a)
    (hbudget : (T : ℝ)*c/2 ≤ N) :
    let J := T*(L-1)/2
    F c ≤ (L : ℝ)*a/(T : ℝ) +
      max 0 (c-(N+((J : ℝ)+1)*a)/(T : ℝ)) := by
  dsimp only
  let J := T*(L-1)/2
  let q : ℝ := (N+((J : ℝ)+1)*a)/(T : ℝ)
  let e := min c q
  have ha0 := ha.positive
  have hT0 : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hLa : ((L-1 : ℕ) : ℝ)*a ≤ c :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) ha0.le).trans hlow
  have hNat : T*(L-1) ≤ 2*(J+1) := by dsimp only [J]; omega
  have hReal : (T : ℝ)*((L-1 : ℕ) : ℝ) ≤ 2*((J : ℝ)+1) := by exact_mod_cast hNat
  have h₂ := mul_le_mul_of_nonneg_right hReal ha0.le
  have h₃ := mul_le_mul_of_nonneg_left hLa hT0.le
  have hr : ((L-1 : ℕ) : ℝ)*a ≤ q := by
    apply (le_div_iff₀ hT0).mpr
    nlinarith only [h₂,h₃,hbudget]
  have helo : ((L-1 : ℕ) : ℝ)*a ≤ e := le_min hLa hr
  have hehi : e ≤ c := min_le_left _ _
  have heq : e ≤ q := min_le_right _ _
  have hwindow (i : ℕ) (hi : i < L) : 0 ≤ e-(i : ℝ)*a := by
    have h := mul_le_mul_of_nonneg_right
      (show (i : ℝ) ≤ ((L-1 : ℕ) : ℝ) by exact_mod_cast (show i ≤ L-1 by omega)) ha0.le
    exact sub_nonneg.mpr (h.trans helo)
  have hbudget' : (T : ℝ)*e ≤ N+((J : ℝ)+1)*a := by
    have hh := (le_div_iff₀ hT0).mp heq
    simpa only [mul_comm e _] using hh
  obtain ⟨rows, hrows, havg⟩ := exists_balanced_layer_rows L T hT
  let f (i : ℕ) := aperyMass F a (e-(i : ℝ)*a)
  have hrow (i : ℕ) (hi : i ∈ Finset.range L) : ((rows i).map f).sum ≤ a := by
    obtain ⟨hlen,hmem,hidx⟩ := hrows i (Finset.mem_range.mp hi)
    have hta : ((rows i).map (fun j : ℕ => e-(j : ℝ)*a)).sum ≤ N+a := by
      rw [threshold_list_sum, hlen]
      have hh : (J : ℝ) ≤ ((rows i).sum : ℝ) := by exact_mod_cast hidx
      have hh' := mul_le_mul_of_nonneg_right hh ha0.le
      nlinarith only [hbudget',hh']
    have hnon t (ht : t ∈ (rows i).map (fun j : ℕ => e-(j : ℝ)*a)) : 0≤t := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact hwindow j (hmem j hj)
    simpa only [f, List.map_map, Function.comp_def] using ha.targetWindow _ hnon hta
  have hav : (T : ℝ)*(∑ i ∈ Finset.range L, f i) ≤ (L : ℝ)*a := by
    rw [← havg f]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i hi => hrow i hi))
  have hz : F (e-(L : ℝ)*a)=0 := hzero _ (by linarith only [hehi,hhi])
  have ht : (∑ i ∈ Finset.range L, f i) = F e := by
    simpa only [f, hz, sub_zero] using apery_telescope F a e L
  rw [ht] at hav
  have hb : F e ≤ (L : ℝ)*a/(T : ℝ) := by
    apply (le_div_iff₀ hT0).mpr
    simpa only [mul_comm (F e) _] using hav
  have hd := hunit e c hehi
  have he : c-e=max 0 (c-q) := by
    by_cases hc : c≤q
    · rw [show e=c from min_eq_left hc, sub_self, max_eq_left (sub_nonpos.mpr hc)]
    · have hq : q≤c := le_of_not_ge hc
      rw [show e=q from min_eq_right hq, max_eq_right (sub_nonneg.mpr hq)]
  rw [he] at hd
  change F c ≤ (L : ℝ)*a/(T : ℝ)+max 0 (c-q)
  linarith only [hb,hd]

end JSP000299
