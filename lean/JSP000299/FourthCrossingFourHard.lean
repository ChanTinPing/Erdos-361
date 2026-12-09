import JSP000299.FourthCrossingFourRows
import JSP000299.LevSelectedShift
import JSP000299.LevActualShiftObstruction

open Filter Topology
open scoped Classical
namespace JSP000299.FourthCrossing
open Certificates

theorem four_hard_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hne : ∀ᶠ i in atTop, 2∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A) (hA0 : 59/54≤A) (hA1 : A≤11/10) :
    F capR≤1 := by
  let V := capR-3*A
  let w := F V
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  have hVr : V=capR-3*A := rfl
  have hA' : 0<A := by linarith only [hA0]
  have hav : A<V := by linarith only [hVr,hc,hA1]
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  have hp := four_first_three9 F A hT (by linarith only [hA0]) (by linarith only [hc,hA1])
  by_contra! hbad
  have hW : 1-9*A/11<w := by
    change F capR≤9*A/11+w at hp
    linarith only [hp,hbad]
  have hw' : 0<w := by linarith only [hW,hA1]
  have hF : F A<F V := by rw [hFA]; exact hw'
  obtain ⟨φ,b,B,g,k,hφ,hBV,hg,hk,hspan,hB,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA hA' hav hF
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  let n₁ := n ∘ φ
  let a₁ := a ∘ φ
  let v (i : ℕ) := ⌊V*r₁ i⌋₊
  let P (i : ℕ) := (Finset.Icc (a₁ i) (v i)).filter (·∈S₁ i)
  have hφ' := hφ.tendsto_atTop
  have p₁ := RealizedPrefixLimit_on_subsequence p hφ
  have hn₁ : ∀ᶠ i in atTop, n₁ i∉S₁ i := hφ'.eventually hn
  have hne₁ : ∀ᶠ i in atTop, 2∣n₁ i := hφ'.eventually hne
  have hN₁ : Tendsto (fun i => (n₁ i:ℝ)/r₁ i) atTop (𝓝 targetR) := hN.comp hφ'
  have hA₁ : Tendsto (fun i => (a₁ i:ℝ)/r₁ i) atTop (𝓝 A) := hA.comp hφ'
  have hv := tendsto_floor_mul_div r₁ p₁.scaleTop V (hA'.trans hav).le
  have ha₁ : ∀ᶠ i in atTop, 0<a₁ i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hav' : ∀ᶠ i in atTop, a₁ i≤v i := by
    filter_upwards [hA₁.eventually_lt hv hav,p₁.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i hi hr
    exact_mod_cast ((div_lt_div_iff_of_pos_right hr).mp hi).le
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r₁ i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p₁ a₁ v ha₁ hav' hA₁ hv
    rw [hFA,sub_zero] at H
    exact H
  change (g:ℝ)*(k:ℝ)*(F V-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(k:ℝ)*w≤B-A at hspan
  have hType : (g=1 ∧ k=1) ∨ (g=1 ∧ k=2) ∨ (g=2 ∧ k=1) := by
    have hprod : g*k<3 := by
      by_contra! H
      have HR : (3:ℝ)≤(g:ℝ)*(k:ℝ) := by exact_mod_cast H
      have H' := mul_le_mul_of_nonneg_right HR hw'.le
      linarith only [H',hBV,hspan,hVr,hc,hW,hA0]
    have h1 := Nat.le_mul_of_pos_right g hk
    have h2 := Nat.le_mul_of_pos_left k hg
    have h3 : g≤2 := by omega
    have h4 : k≤2 := by omega
    interval_cases g <;> interval_cases k <;> norm_num at *
  have H₀ (H : 2*k≤10) (hcong : ∀ᶠ i in atTop,(g:ℤ)∣(n₁ i:ℤ)-10*(a₁ i:ℤ)) :=
    lev_actual_shift_obstruction (P:=P) a₁ b n₁ (fun _=>0) 10 0 g k H
      p₁.scaleTop hA₁ hB hN₁
      (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
      hmass hsrc hn₁ (Eventually.of_forall (fun i => (S₁ i).zero_mem))
      (by simpa using hcong) (by norm_num [hnR])
  rcases hType with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have H := H₀ (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H hspan
    have H' := H.resolve_left (by push_neg; linarith only [hW,hBV,hVr,hc,hnR,hA1])
    have hBtop : 10*A+8*(B-A)+2*w≤12 := by linarith only [H',hnR]
    let D := 2*(B-A)-2*w
    let l (j k : ℝ) := (targetR-j*B+D)/k
    let u (j k : ℝ) := (targetR-j*A-D)/k
    have hD : D=2*(B-A)-2*w := rfl
    have hstart : l 9 1<V := by
      dsimp only [l]; linarith only [hnR,hVr,hc,hD,hspan,hW,hA0,hA1]
    have h12 : l 7 2<u 9 1 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have h23 : l 5 2<u 8 1 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have h34 : l 3 2<u 7 1 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have h1rev : V≤u 7 2 := by
      dsimp only [u]; linarith only [hnR,hD,hW,hBtop,hVr,hc,hA0,hA1]
    have h2rev : l 8 1≤u 5 2 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have h3rev : l 7 1≤u 3 2 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have hG1 : u 7 2≤l 8 1 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have hG2 : u 5 2≤l 7 1 := by
      dsimp only [l,u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1]
    have hG3 : u 3 2≤capR := by
      dsimp only [u]; linarith only [hnR,hD,hspan,hW,hBtop,hA0,hA1,hc]
    have no (j t : ℕ) (hj : 2≤j) {x : ℝ} (hx : x≤capR)
        (ht : t=1 ∨ t=2)
        (hl : l j t<x) (hr : x<u j t) : ¬SelectedLimit S₁ r₁ x := by
      have ht0 : (0:ℝ)<(t:ℝ) := by rcases ht with rfl|rfl <;> norm_num
      have hlow := (div_lt_iff₀ ht0).mp hl
      have hhigh := (lt_div_iff₀ ht0).mp hr
      apply lev_no_selectedLimit_step_one (P:=P) a₁ b n₁ j t 1 hj
        p₁.scaleTop hA₁ hB hN₁ hmass hsrc hn₁
      · rcases ht with rfl|rfl <;> norm_num <;> linarith only [hx,hc,hnR]
      · norm_num; linarith only [hhigh,hD]
      · norm_num; linarith only [hlow,hD]
    have span₁ : F (u 7 2)=F V := by
      apply profile_constant_of_no_selected_open p₁ (hA'.trans hav).le h1rev
      intro x hx hx'
      have hxC := hx'.le.trans (hG1.trans (h2rev.trans (hG2.trans (h3rev.trans hG3))))
      by_cases H : x<u 9 1
      · exact no 9 1 (by decide) hxC (.inl rfl)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using hstart.trans hx)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using H)
      · exact no 7 2 (by decide) hxC (.inr rfl)
          (by simpa only [Nat.cast_ofNat] using h12.trans_le (le_of_not_gt H))
          (by simpa only [Nat.cast_ofNat] using hx')
    have span₂ : F (u 5 2)=F (l 8 1) := by
      apply profile_constant_of_no_selected_open p₁ ((hA'.trans hav).le.trans (h1rev.trans hG1)) h2rev
      intro x hx hx'
      have hxC := hx'.le.trans (hG2.trans (h3rev.trans hG3))
      by_cases H : x<u 8 1
      · exact no 8 1 (by decide) hxC (.inl rfl)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using hx)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using H)
      · exact no 5 2 (by decide) hxC (.inr rfl)
          (by simpa only [Nat.cast_ofNat] using h23.trans_le (le_of_not_gt H))
          (by simpa only [Nat.cast_ofNat] using hx')
    have span₃ : F (u 3 2)=F (l 7 1) := by
      apply profile_constant_of_no_selected_open p₁ ((hA'.trans hav).le.trans (h1rev.trans
        (hG1.trans (h2rev.trans hG2)))) h3rev
      intro x hx hx'
      have hxC := hx'.le.trans hG3
      by_cases H : x<u 7 1
      · exact no 7 1 (by decide) hxC (.inl rfl)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using hx)
          (by simpa only [Nat.cast_ofNat,Nat.cast_one] using H)
      · exact no 3 2 (by decide) hxC (.inr rfl)
          (by simpa only [Nat.cast_ofNat] using h34.trans_le (le_of_not_gt H))
          (by simpa only [Nat.cast_ofNat] using hx')
    obtain ⟨_,_,hu⟩ := realized_standard_prefix_bounds p
    have hI₁ := hu (u 7 2) (l 8 1) hG1
    have hI₂ := hu (u 5 2) (l 7 1) hG2
    have hI₃ := hu (u 3 2) capR hG3
    rw [span₁] at hI₁
    rw [span₂] at hI₂
    rw [span₃] at hI₃
    change F (l 8 1)-w≤l 8 1-u 7 2 at hI₁
    dsimp only [l,u] at hI₁ hI₂ hI₃
    push_cast at hI₁ hI₂ hI₃
    linarith only [hI₁,hI₂,hI₃,hbad,hD,hW,hBtop,hspan,hc,hnR,hA0,hA1]
  · have H := H₀ (by decide) (Eventually.of_forall (fun _ => by norm_num))
    norm_num at H hspan
    rcases H with H|H
    · linarith only [H,hW,hBV,hVr,hc,hnR,hA0]
    · linarith only [H,hW,hspan,hnR,hA1]
  · have H := H₀ (by decide) (hne₁.mono (fun i HH => by norm_num; omega))
    norm_num at H hspan
    rcases H with H|H
    · linarith only [H,hW,hBV,hVr,hc,hnR,hA1]
    · linarith only [H,hW,hspan,hnR,hA1]

end JSP000299.FourthCrossing
