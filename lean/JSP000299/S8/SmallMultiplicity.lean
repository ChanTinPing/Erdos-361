import JSP000299.S8.Base

open Filter Topology
open scoped BigOperators
namespace JSP000299
open Certificates

private theorem threshold_list_sum_for_window (js : List ℕ) (c a : ℝ) :
    (js.map (fun j : ℕ => c-(j:ℝ)*a)).sum=
      (js.length:ℝ)*c-(js.sum:ℝ)*a := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]; ring

private theorem window_telescope (F : ℝ→ℝ) (a C : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, aperyMass F a (C-(i:ℝ)*a) = F C-F (C-(L:ℝ)*a) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,aperyMass,Nat.cast_succ]
    rw [show C-(k:ℝ)*a-a=C-((k:ℝ)+1)*a by ring]
    ring

/-- Balanced complete average of a block in the Apéry ladder, without
a zero initial segment assumption. The lower endpoint can be nonzero. -/
theorem balanced_apery_window (F : ℝ→ℝ) (N a C : ℝ) (T L : ℕ) (hT : 2≤T)
    (ht : TrueAperyModulus F N a) (hB : (L:ℝ)*a≤C)
    (hbudget : (T:ℝ)*C≤N+(((T*(L-1)/2:ℕ):ℝ)+1)*a) :
    (T:ℝ)*(F C-F (C-(L:ℝ)*a))≤(L:ℝ)*a := by
  obtain ⟨rows,hrows,havg⟩ := exists_balanced_layer_rows L T hT
  let f (i : ℕ) := aperyMass F a (C-(i:ℝ)*a)
  have hrow (i : ℕ) (hi : i∈Finset.range L) : ((rows i).map f).sum≤a := by
    obtain ⟨hlen,hmem,hs⟩ := hrows i (Finset.mem_range.mp hi)
    have hb : ((rows i).map (fun j : ℕ => C-(j:ℝ)*a)).sum≤N+a := by
      rw [threshold_list_sum_for_window,hlen]
      have hsR : ((T*(L-1)/2:ℕ):ℝ)≤(((rows i).sum:ℕ):ℝ) := by exact_mod_cast hs
      have hs' := mul_le_mul_of_nonneg_right hsR ht.positive.le
      nlinarith only [hs',hbudget]
    have hnon t (h : t∈(rows i).map (fun j : ℕ => C-(j:ℝ)*a)) : 0≤t := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast (hmem j hj).le) ht.positive.le).trans hB)
    simpa only [f,List.map_map,Function.comp_def] using ht.targetWindow _ hnon hb
  have h : (T:ℝ)*(∑ i∈Finset.range L,f i)≤(L:ℝ)*a := by
    rw [←havg f]
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i hi => hrow i hi))
  change (T:ℝ)*(∑ i ∈ Finset.range L, aperyMass F a (C-(i:ℝ)*a))≤(L:ℝ)*a at h
  rwa [window_telescope] at h

namespace S8

/-- All sufficiently deep positive multiplicities (L≥15). Two even
averages give a direct rational margin, bypassing integration and an
unbounded family of ordinary cells. -/
theorem ordinary_ge_fifteen (F : ℝ→ℝ) (A : ℝ) (L : ℕ) (hL : 15≤L)
    (hT : TrueAperyModulus F targetR A) (hlo : (L:ℝ)*A≤capR)
    (hhi : capR≤((L:ℝ)+1)*A) (hz : ∀ t≤A,F t=0) : F capR≤1 := by
  let C := capR
  let N := targetR
  let q : ℝ := 24/7/A+1/2
  let m := ⌈q⌉₊
  let D := C-(m:ℝ)*A
  let K := L-m
  have hc : C=59/14 := rfl
  have hn : N=10 := rfl
  have ha := hT.positive
  have hq : 0<q := by dsimp only [q]; positivity
  have hqA : q*A=24/7+A/2 := by dsimp only [q]; field_simp <;> ring
  have hM1 : 24/7+A/2≤(m:ℝ)*A := by
    rw [←hqA]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil q) ha.le
  have hM2 : (m:ℝ)*A<24/7+3*A/2 := by
    have h := Nat.ceil_lt_add_one hq.le
    have h' := mul_lt_mul_of_pos_right h ha
    change (m:ℝ)*A<(q+1)*A at h'
    nlinarith only [h',hqA]
  have hA0 : A≤59/210 := by
    have H := mul_le_mul_of_nonneg_right (by exact_mod_cast hL : (15:ℝ)≤L) ha.le
    linarith only [H,hlo,hc]
  have hm1 : 1≤m := by
    by_contra! h
    have h0 : m=0 := by omega
    norm_num [h0] at hM1
    linarith only [ha,hM1]
  have hmL : m<L := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (L:ℝ)≤m) ha.le
    linarith only [H,hhi,hM2,hA0,hc]
  have hK1 : 1≤K := by dsimp only [K]; omega
  have hKR : (K:ℝ)=(L:ℝ)-(m:ℝ) := by dsimp only [K]; exact Nat.cast_sub hmL.le
  have hdLo : (K:ℝ)*A≤D := by
    dsimp only [D]
    rw [hKR]
    linarith only [hlo]
  have hnM : 4*(m-1)/2=2*(m-1) := by omega
  have hnK : 16*(K-1)/2=8*(K-1) := by omega
  have hb1 : (4:ℝ)*C≤N+(((4*(m-1)/2:ℕ):ℝ)+1)*A := by
    rw [hnM,Nat.cast_mul,Nat.cast_sub hm1]
    norm_num
    linarith only [hc,hn,hM1]
  have hb2 : (16:ℝ)*D≤N+(((16*(K-1)/2:ℕ):ℝ)+1)*A := by
    rw [hnK,Nat.cast_mul,Nat.cast_sub hK1]
    norm_num
    dsimp only [D]
    rw [hKR]
    linarith only [hc,hn,hM1,hhi,hA0]
  have H₁ := balanced_apery_window F N A C 4 m (by decide) hT
    (by linarith only [hc,hM2,hA0]) hb1
  have H₂ := balanced_apery_window F N A D 16 K (by decide) hT hdLo hb2
  change 4*(F C-F D)≤(m:ℝ)*A at H₁
  change 16*(F D-F (D-(K:ℝ)*A))≤(K:ℝ)*A at H₂
  have hzero : F (D-(K:ℝ)*A)=0 := hz _ (by dsimp only [D]; rw [hKR]; linarith only [hhi])
  rw [hzero,sub_zero,hKR] at H₂
  change F C≤1
  linarith only [H₁,H₂,hM2,hlo,hA0,hc]

end S8
end JSP000299
