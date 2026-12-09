import JSP000299.FourthCrossingArbitraryBands
import JSP000299.LevActualShiftObstruction
import JSP000299.LevWindowExtract

open Filter Topology
open scoped Classical
namespace JSP000299.FourthCrossing
open Certificates

noncomputable def threeGap (a : ℝ) : ℝ := (capR-a)/2

/-- The four-fold cap score, when applied to a genuine selected b rather
than the least element a, excludes the full middle gap in the first
three-layer selected part. -/
theorem threeLayer_gap
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hz : ∀ t≤A, F t=0) (hA : 3*A≤capR) (hbad : 1<F capR) :
    ∀ b, threeGap A≤b → b≤9/5 → ¬SelectedLimit S r b := by
  intro b hG hb
  have hc : capR=23/5 := rfl
  have hg : threeGap A=(capR-A)/2 := rfl
  have hb0 : 32/25≤b := by linarith only [hc,hg,hA,hG]
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  apply no_selected_of_modulus_score p n hn hdiv hN hbad (by linarith only [hb0])
  intro ht
  exact low_two_score F b ht hm hu hb0 hb (hz _ (by linarith only [hg,hG]))

theorem threeLayer_mass (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A, F t=0) (hA0 : 4/3≤A) (hA1 : 3*A≤capR) (hA2 : capR≤4*A) :
    F capR≤5*A/8+F (capR-2*A) := by
  have hc : capR=23/5 := rfl
  have H := low_two_mass F A hT (by linarith only [hA0]) (by linarith only [hc,hA1])
  unfold aperyMass at H
  rw [show capR-A-A=capR-2*A by ring] at H
  linarith only [H]

/-- Low-only branch of the genuine three-layer middle window. -/
theorem threeLayers_low_only
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hAlo : 4/3≤A) (hAhi : 3*A≤capR)
    (hbad : 1-5*A/8<F (threeGap A)) : False := by
  let V := threeGap A
  let w := F V
  have hc : capR=23/5 := rfl
  have hnR : targetR=12 := rfl
  have hv : V=(capR-A)/2 := rfl
  have ha0 : 0<A := by linarith only [hAlo]
  have hwB : 1-5*A/8<w := hbad
  have hw0 : 0<w := by linarith only [hwB,hAhi,hc]
  have hAval : A≤V := by linarith only [hv,hAhi]
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  obtain ⟨_,_,hu⟩ := realized_standard_prefix_bounds p
  have hB := hu A V hAval
  rw [hFA,sub_zero] at hB
  change w≤V-A at hB
  have H52 : A<52/35 := by linarith only [hv,hB,hc,hwB]
  have hAV : A<V := by linarith only [hv,hB,hw0]
  have hF : F A<F V := by rw [hFA]; exact hw0
  obtain ⟨φ,b,B,g,κ,hφ,hBV,hg,hκ,hspan,hBlim,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA ha0 hAV hF
  let S' := S ∘ φ
  let r' := r ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let v (i : ℕ) := ⌊V*r' i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  have hφ' := hφ.tendsto_atTop
  have p' := RealizedPrefixLimit_on_subsequence p hφ
  have hA' : Tendsto (fun i => (a' i:ℝ)/r' i) atTop (𝓝 A) := hA.comp hφ'
  have hB' : Tendsto (fun i => (b i:ℝ)/r' i) atTop (𝓝 B) := hBlim
  have hN' : Tendsto (fun i => (n' i:ℝ)/r' i) atTop (𝓝 targetR) := hN.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  change (g:ℝ)*(κ:ℝ)*(F V-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  change (g:ℝ)*(κ:ℝ)*w≤B-A at hspan
  have hprod : g*κ<2 := by
    by_contra! h
    have H : (2:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast h
    have HH := mul_le_mul_of_nonneg_right H hw0.le
    linarith only [HH,hspan,hBV,hv,hc,hwB,hAlo]
  have hp1 := Nat.le_mul_of_pos_right g hκ
  have hp2 := Nat.le_mul_of_pos_left κ hg
  have hge : g=1 := by omega
  have hke : κ=1 := by omega
  subst g κ
  norm_num at hspan
  have hvlim : Tendsto (fun i => (v i:ℝ)/r' i) atTop (𝓝 V) :=
    tendsto_floor_mul_div r' p'.scaleTop V (ha0.trans hAV).le
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hvlim hAV,p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i h hp
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp h).le
  have hapos : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r' i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hapos hav hA' hvlim
    rw [hFA,sub_zero] at H
    exact H
  have hZero : Tendsto (fun i : ℕ => ((0:ℕ):ℝ)/r' i) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  have H := lev_actual_shift_obstruction (S:=S') (P:=P) a' b n' (fun _ => 0) 8 0 1 1
    (by decide) p'.scaleTop hA' hB' hN' hZero hmass hsrc hNO
    (Eventually.of_forall (fun i => (S' i).zero_mem)) (Eventually.of_forall (fun _ => by norm_num))
    (by norm_num [targetR])
  norm_num [targetR] at H
  rcases H with H|H
  · linarith only [H,hBV,hv,hc,hwB,H52]
  · linarith only [H,hspan,hwB,hAlo]

end JSP000299.FourthCrossing
