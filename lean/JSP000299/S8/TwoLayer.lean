import JSP000299.S8.TwoLayerParity
import JSP000299.LevActualShiftObstruction

open Filter Topology
open scoped Classical
namespace JSP000299.S8
open Certificates

theorem twoLayers_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hlo : capR≤3*A) (hhi : 2*A≤capR) :
    F capR≤1 := by
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  by_cases hs : A≤8/5
  · exact two_small_score F A hT hlo hhi hs hz
  have hs' := (lt_of_not_ge hs).le
  by_contra! hbad
  have Hgap := twoGap_excluded p n A hn hd hN hz hbad
  have hgapR : twoGap A=(targetR-3*A)/2 := rfl
  have hA2 : A<2 := by
    by_contra! H
    exact Hgap A hT.positive (by linarith only [hgapR,hnR,H])
      (by linarith only [hhi,hc]) (SelectedLimit_of_tendsto a (ha.mono (fun _ H=>H.2.1)) hA)
  let D := twoGap A
  let w := F D
  have hD : D=(targetR-3*A)/2 := rfl
  have hD0 : 0<D := by linarith only [hD,hnR,hA2]
  have hAD : A<D := by linarith only [hD,hnR,hA2]
  have Hconst (x : ℝ) (h1 : D≤x) (h2 : x≤3) : F x=F D := by
    apply profile_constant_of_no_selected_open p hD0.le h1
    intro b hb hb'
    exact Hgap b (hD0.trans hb) hb.le (hb'.le.trans h2)
  have hF₁ := Hconst (capR-A) (by linarith only [hD,hc,hnR,hs']) (by linarith only [hs',hc])
  have hF₂ : F 3=w := Hconst 3 (by linarith only [hD,hnR,hs']) le_rfl
  have hUpper := two_upper_first F A hT hlo hhi hz
  rw [hF₁] at hUpper
  change F capR≤A/2+w/2 at hUpper
  have hW : 2-A<w := by linarith only [hUpper,hbad]
  have hw' : 0<w := by linarith only [hW,hA2]
  have hFA := hz A le_rfl
  have hF : F A<F D := by rw [hFA]; exact hw'
  obtain ⟨φ,b,B,g,k,hφ,hBD,hg,hk,hspan,hB,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA hT.positive hAD hF
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  let n₁ := n ∘ φ
  let a₁ := a ∘ φ
  let v (i : ℕ) := ⌊D*r₁ i⌋₊
  let P (i : ℕ) := (Finset.Icc (a₁ i) (v i)).filter (·∈S₁ i)
  have hφ' := hφ.tendsto_atTop
  have p₁ := RealizedPrefixLimit_on_subsequence p hφ
  have hN₁ : Tendsto (fun i => (n₁ i:ℝ)/r₁ i) atTop (𝓝 targetR) := hN.comp hφ'
  have hA₁ : Tendsto (fun i => (a₁ i:ℝ)/r₁ i) atTop (𝓝 A) := hA.comp hφ'
  have hn₁ : ∀ᶠ i in atTop,n₁ i∉S₁ i := hφ'.eventually hn
  have hne₁ : ∀ᶠ i in atTop,2∣n₁ i := hφ'.eventually (hd 2 (by decide))
  have hv := tendsto_floor_mul_div r₁ p₁.scaleTop D hD0.le
  have ha₁ : ∀ᶠ i in atTop,0<a₁ i := hφ'.eventually (ha.mono (fun _ H=>H.1))
  have hav : ∀ᶠ i in atTop,a₁ i≤v i := by
    filter_upwards [hA₁.eventually_lt hv hAD,p₁.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i h hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hi).mp h).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r₁ i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₁ a₁ v ha₁ hav hA₁ hv
    rw [hFA,sub_zero] at H
    exact H
  change (g:ℝ)*(k:ℝ)*(F D-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(k:ℝ)*w≤B-A at hspan
  have hType : (g=1 ∧ k=1) ∨ (g=1 ∧ k=2) ∨ (g=2 ∧ k=1) := by
    have hprod : g*k<3 := by
      by_contra! H
      have HR : (3:ℝ)≤(g:ℝ)*(k:ℝ) := by exact_mod_cast H
      have H' := mul_le_mul_of_nonneg_right HR hw'.le
      linarith only [H',hspan,hW,hD,hBD,hnR,hA2]
    have h1 := Nat.le_mul_of_pos_right g hk
    have h2 := Nat.le_mul_of_pos_left k hg
    have h3 : g≤2 := by omega
    have h4 : k≤2 := by omega
    interval_cases g <;> interval_cases k <;> norm_num at *
  have Hfold (H : 2*k≤5) (Hcong : ∀ᶠ i in atTop,(g:ℤ)∣(n₁ i:ℤ)-5*(a₁ i:ℤ)) :=
    lev_actual_shift_obstruction (P:=P) a₁ b n₁ (fun _=>0) 5 0 g k H p₁.scaleTop hA₁ hB hN₁
      (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
      hmass hsrc hn₁ (Eventually.of_forall (fun i=>(S₁ i).zero_mem))
      (by simpa using Hcong) (by norm_num [hnR])
  rcases hType with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have H := Hfold (by decide) (Eventually.of_forall (fun _=>by norm_num))
    norm_num at H hspan
    rcases H with H|H
    · linarith only [H,hBD,hD,hW,hnR,hA2]
    · linarith only [H,hspan,hW,hnR]
  · have H := Hfold (by decide) (Eventually.of_forall (fun _=>by norm_num))
    norm_num at H hspan
    rcases H with H|H
    · linarith only [H,hBD,hD,hW,hnR,hA2]
    · linarith only [H,hspan,hW,hnR,hA2]
  · norm_num at hspan
    have hao : ∀ᶠ i in atTop,¬2∣a₁ i := by
      have H := lev_eventually_no_selected_residue_window (P:=P) a₁ b n₁ (fun _=>0) (fun _=>0) 5 0 2 1
        (by decide) p₁.scaleTop hA₁ hB
        (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
        (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
        hN₁ hmass hsrc hn₁ (by norm_num [hnR])
        (by norm_num; linarith only [hD,hBD,hW,hnR,hA2])
        (by norm_num; linarith only [hspan,hW,hnR,hA2])
      filter_upwards [H,hne₁] with i HH hei hai
      apply HH 0 le_rfl le_rfl (S₁ i).zero_mem
      norm_num
      omega
    by_cases hAHL : 40/21≤A
    · have H := repeated_fixedWindow_endpoint_bound p n 3 (by decide) (U:=3) (V:=capR)
        (by norm_num) (by norm_num [hc]) hn hN
      change 3*(F capR-F 3)≤ max (targetR-3*3) (3*capR-targetR) at H
      rw [max_eq_right (by norm_num [hc,hnR]),hF₂] at H
      linarith only [H,hspan,hBD,hD,hnR,hc,hAHL,hbad]
    · exact not_lt_of_ge
        (twoLayer_odd_upper p₁ a₁ b n₁ hs' (lt_of_not_ge hAHL).le hBD hW hspan hF₂
          hN₁ hA₁ hB hmass hn₁ hne₁ hao hsrc) hbad

end JSP000299.S8
