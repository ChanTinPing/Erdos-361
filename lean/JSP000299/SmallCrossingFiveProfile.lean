import JSP000299.SmallCrossingFiveRows

open Filter Topology
namespace JSP000299
open Certificates

private theorem fifthGap_constant
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ → ℕ) (A : ℝ)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ)))
    (hzero : ∀ t≤A, F t=0) (hmono : Monotone F)
    (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F 7) (hA : 2≤A) (hA' : A≤7/2) :
    F (7-A)=F (fifthGap A) := by
  have H := smallCrossing_adjustableGap p n 5 A (by decide) hn hd
    (by norm_num; exact hN) hzero hmono hunit (by norm_num; exact hbad)
    (s:=fifthGap A) (t:=7-A)
  apply H
  · dsimp [fifthGap]; linarith
  · norm_num; dsimp [fifthGap]; linarith
  · dsimp [fifthGap]; linarith
  · norm_num; linarith

/-- Full reduction of the fifth crossing to its two genuinely physical
exceptions; all row ranges, endpoint ranges, and forced gaps are verified. -/
theorem smallCrossing_realized_upper_five_from_physical
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) {A : ℝ}
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hactual : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x → a i≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (30:ℝ)))
    (hA : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hthree : 208/97<A → A<30/13 → 1<F 7 →
      F (7-2*A)≤1-5*A/13)
    (htwo : 3<A → A<34/11 → 1<F 7 → False) :
    F 7 ≤ 1 := by
  have H := smallCrossing_realized_upper_from_exceptional p n a 5 (by decide) hn hdeep hactual
    (by norm_num; exact hN) hA
  norm_num at H
  apply H
  intro L hL hord hlo hhi
  have hL4 : L≤4 := by
    by_contra! hr
    exact hord (Or.inr (Or.inr hr))
  have hLr : (L : ℝ) ≤ 4 := by exact_mod_cast hL4
  have hmultip := mul_le_mul_of_nonneg_right (show (L:ℝ)+1≤5 by linarith)
    (show 0≤A from ge_of_tendsto hA ((p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))).mono
      (fun _ hi => by positivity)))
  have hApos : 0<A := by linarith only [hmultip,hhi]
  have ht := certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hdeep
    (hactual.mono (fun _ H => H.2.1)) hN hA
  obtain ⟨hmono,_,hunit⟩ := realized_standard_prefix_bounds p
  have hzero := realized_prefix_vanish_to_least p a
    (hactual.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  rcases (show L=2 ∨ L=3 ∨ L=4 by omega) with h|h|h
  · subst L
    norm_num at hlo hhi
    by_contra! hbad
    have hf := fifthGap_constant p n A hn hdeep hN hzero hmono hunit hbad (by linarith) (by linarith)
    have Frow := smallCrossing5_twoLayers_rows F A ht hzero hf hhi hlo
    by_cases h₃ : A≤3
    · exact not_lt_of_ge (Frow.2 h₃) hbad
    have hR := Frow.1 (by linarith)
    by_cases h₄ : 34/11≤A
    · have h₅ : A<10/3 := by
        by_contra! hr
        exact smallCrossing_no_selected_gap p n a 5 A (by decide) hn hdeep
          (by norm_num; exact hN) hzero hunit (by norm_num; exact hbad)
          A hApos (hactual.mono (fun _ H => H.2.1)) hA (by norm_num; linarith)
          (by norm_num; linarith)
      let D := fifthGap A
      have heq : D=(30-5*A)/4 := rfl
      have HR := repeated_fixedWindow_endpoint_bound p n 9 (by decide) (U:=A) (V:=D)
        hApos (by linarith) hn hN
      rw [hzero A le_rfl,sub_zero] at HR
      change 9*F D≤max (30-9*A) (9*D-30) at HR
      rw [max_eq_right (show 30-9*A≤9*D-30 by linarith)] at HR
      change F 7≤A/4+3*F D/4 at hR
      linarith only [hR,HR,hbad,h₄,heq]
    · exact htwo (lt_of_not_ge h₃) (lt_of_not_ge h₄) hbad
  · subst L
    norm_num at hlo hhi
    by_cases halow : 3*A≤6
    · exact smallCrossing5_threeLayer_lowBudget F A ht hzero hunit halow hhi
    by_contra! hbad
    have hf := fifthGap_constant p n A hn hdeep hN hzero hmono hunit hbad (by linarith) (by linarith)
    have hrows := smallCrossing5_threeLayers_rows F A ht hzero hmono hf (by linarith) hlo
    by_cases hαlo : A≤208/97
    · exact not_lt_of_ge (hrows.2 hαlo) hbad
    have hαhi : A<30/13 := by
      by_contra! hr
      have h2sel : ∀ᶠ i in atTop, a i+a i∈S i :=
        hactual.mono fun i H => (S i).add_mem H.2.1 H.2.1
      have ht₂ := hA.add hA
      simp only [←add_div] at ht₂
      exact smallCrossing_no_selected_gap p n (fun i => a i+a i) 5 A (by decide) hn hdeep
        (by norm_num; exact hN) hzero hunit (by norm_num; exact hbad)
        (A+A) (by linarith) h2sel (by push_cast; exact ht₂)
        (by norm_num; linarith) (by norm_num; linarith)
    have B := hthree (lt_of_not_ge hαlo) hαhi hbad
    linarith only [B,hrows.1,hbad]
  · subst L
    norm_num at hlo hhi
    exact smallCrossing5_fourLayers F A ht hzero hunit hlo hhi

end JSP000299
