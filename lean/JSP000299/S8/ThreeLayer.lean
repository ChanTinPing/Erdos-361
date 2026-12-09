import JSP000299.S8.ThreeLayerPartition
import JSP000299.S8.ThreeLayerArcMass

open Filter Topology
open scoped Classical
namespace JSP000299.S8
open Certificates

/-- The analytic endgame, beginning with an extracted early section. The
same theorem handles the high-A range and all low-only residual boxes
whose actual early maximum obeys the stated bounds. -/
theorem threeLayer_close_of_low_early_section
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {P : ℕ→Finset ℕ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n a b : ℕ→ℕ) {A B w : ℝ} {g κ : ℕ}
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hP : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) g κ)
    (hg : 0<g) (hκ : 0<κ) (hspan : (g:ℝ)*(κ:ℝ)*w≤B-A)
    (hA0 : 17/14≤A) (hAcap : 3*A≤capR) (hAtail : capR≤4*A)
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hEarly : F (capR-2*A)=w) (hLow : B<3/2)
    (hbad : 1<F capR) : False := by
  let L := B-A
  let d := L-w
  have hc : capR=59/14 := rfl
  have hn0 : targetR=10 := rfl
  have hgap := no_selected_gapD p n A hn hdiv hN hz hAcap hbad
  have hsB : SelectedLimit S r B :=
    SelectedLimit_of_tendsto b (hP.mono (fun _ hi => hi.included _ hi.max_mem)) hB
  have hd : gapD A=135/28-3*A/2 := rfl
  have hPlow : L≤135/56-7*A/4 := by
    by_contra! h
    apply hgap (2*B) (by dsimp only [L] at h; linarith only [hd,h]) (by linarith only [hLow])
    exact hsB.twice
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hcount := three_layer_early_mass F A hT hm hu hz hA0 hAcap hAtail hbad
  rw [hEarly] at hcount
  have hw0 : 0<w := by
    rcases le_total A (37/28) with h|h
    · linarith only [hcount.1 h]
    · linarith only [hcount.2.2 h,hAcap,hc]
  have hG1 : g*κ≥1 := Nat.mul_pos hg hκ
  have hG1r : (1:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hG1
  have hws : w≤L := by
    have H := mul_le_mul_of_nonneg_right hG1r hw0.le
    linarith only [H,hspan]
  have hA37 : A≤37/28 := by
    by_contra! h
    have H := hcount.2.2 h.le
    linarith only [h,hPlow,hws,H]
  have hwm : 5/42<w := hcount.1 hA37
  have hwslope : 2*A/5-27/70<w := hcount.2.1 hA37
  have hWstrong : 47/84-A/3<w := by
    rw [←hEarly]
    exact three_layer_early_mass_aligned p a A
      (hP.mono (fun _ hi => hi.included _ hi.min_mem)) hA hz hT
      (by linarith only [hA0]) hA37 hAtail hbad
  have hDense : L<2*w := by linarith only [hPlow,hWstrong,hA0]
  have hG2 : g*κ<2 := by
    by_contra! h
    have H : (2:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast h
    have H' := mul_le_mul_of_nonneg_right H hw0.le
    linarith only [H',hspan,hDense]
  have hp1 := Nat.le_mul_of_pos_right g hκ
  have hp2 := Nat.le_mul_of_pos_left κ hg
  have hGeq : g=1 := by omega
  have hKeq : κ=1 := by omega
  rw [hGeq,hKeq] at hP
  have hdp : 0≤d := by dsimp only [d]; linarith only [hws]
  have H7 := rankOne_lev_physicalInterval 7 (by decide) p.scaleTop hA hB hw hP
    (by norm_num; dsimp only [d,L] at hdp; linarith only [hdp,hA0])
    (by norm_num; dsimp only [d,L] at *; linarith only [hA0,hwm,hws])
  change CompletePhysicalInterval S r (7*A+2*d) (7*B-2*d) at H7
  have h7L : 7*A+2*d<targetR := by
    dsimp only [d]
    linarith only [hA37,hPlow,hwm,hn0]
  have h7R : 7*B-2*d≤targetR := by
    by_contra! hh
    exact not_lt_of_ge (H7.avoid n p.scaleTop hn hN hh) h7L
  have h7 : 7*A+5*L+2*w≤10 := by dsimp only [d,L] at h7R ⊢; linarith only [h7R,hn0]
  have hAhi : A≤127/98 := by linarith only [h7,hws,hwslope]
  have hCase : 5/4≤A ∨ (A≤5/4 ∧ A+L≤61/42 ∧ 10≤8*A+2*(L-w)) := by
    by_cases hAlo : 5/4≤A
    · exact Or.inl hAlo
    · have hAl : A<5/4 := lt_of_not_ge hAlo
      have H8 := rankOne_lev_physicalInterval 8 (by decide) p.scaleTop hA hB hw hP
        (by norm_num; dsimp only [d,L] at hdp; linarith only [hdp,hA0])
        (by norm_num; dsimp only [d,L] at *; linarith only [hA0,hwm,hws])
      change CompletePhysicalInterval S r (8*A+2*d) (8*B-2*d) at H8
      have h8R : targetR<8*B-2*d := by dsimp only [d,L] at *; linarith only [hn0,hA0,hwm,hws]
      have h8 := H8.avoid n p.scaleTop hn hN h8R
      exact Or.inr ⟨hAl.le,by linarith only [h7,hWstrong,hA0],by
        dsimp only [d] at h8; linarith only [h8,hn0]⟩
  exact threeLayer_true_partition p n a b hn hN hA hB hw hP
    ⟨hA0,hAhi,hwm,hwslope,hws,hPlow,h7,hCase⟩ hgap hEarly hbad

/-- The entire high-A analytic three-layer range, in the original
realized semigroup prefix interface. -/
theorem threeLayers_high_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, 0<a i ∧ a i∈S i ∧ ∀ x∈S i, 0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hAcap : 3*A≤capR) (hAtail : capR≤4*A) (hAh : 62/49≤A) : F capR≤1 := by
  by_contra! hbad
  let W := capR-2*A
  let w := F W
  have hc : capR=59/14 := rfl
  have hA0 : 17/14≤A := by linarith only [hAh]
  have ha0 : 0<A := by linarith only [hA0]
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp => H.2.2 x hx hp)) hA
  have hFA := hz A le_rfl
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have hcount := three_layer_early_mass F A hT hm hu hz hA0 hAcap hAtail hbad
  have hw0 : 0<w := by
    rcases le_total A (37/28) with h|h
    · change 0<F (capR-2*A)
      linarith only [hcount.1 h]
    · change 0<F (capR-2*A)
      linarith only [hcount.2.2 h,hAcap,hc]
  have hwA : F A<F W := by rw [hFA]; exact hw0
  have hAV : A<W := by by_contra! hh; exact not_lt_of_ge (hm hh) hwA
  obtain ⟨φ,b,B,g,κ,hφ,hBV,hg,hκ,hspan,hBlim,hsrc⟩ :=
    exists_realized_lev_profile_section p a ha hA ha0 hAV hwA
  let S' := S ∘ φ
  let r' := r ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let v (i : ℕ) := ⌊W*r' i⌋₊
  let P (i : ℕ) := (Finset.Icc (a' i) (v i)).filter (·∈S' i)
  have hφ' := hφ.tendsto_atTop
  have p' := RealizedPrefixLimit_on_subsequence p hφ
  have hA' : Tendsto (fun i => (a' i:ℝ)/r' i) atTop (𝓝 A) := hA.comp hφ'
  have hB' : Tendsto (fun i => (b i:ℝ)/r' i) atTop (𝓝 B) := hBlim
  have hN' : Tendsto (fun i => (n' i:ℝ)/r' i) atTop (𝓝 targetR) := hN.comp hφ'
  have hNO : ∀ᶠ i in atTop, n' i∉S' i := hφ'.eventually hn
  have hdv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n' i := fun d hh => hφ'.eventually (hdiv d hh)
  change (g:ℝ)*(κ:ℝ)*(F W-F A)≤B-A at hspan
  rw [hFA,sub_zero] at hspan
  have hvlim : Tendsto (fun i => (v i:ℝ)/r' i) atTop (𝓝 W) :=
    tendsto_floor_mul_div r' p'.scaleTop W (ha0.trans hAV).le
  have hav : ∀ᶠ i in atTop, a' i≤v i := by
    filter_upwards [hA'.eventually_lt hvlim hAV,p'.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i h hp
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp h).le
  have hapos : ∀ᶠ i in atTop, 0<a' i := hφ'.eventually (ha.mono (fun _ H => H.1))
  have hmass : Tendsto (fun i => ((P i).card:ℝ)/r' i) atTop (𝓝 w) := by
    have H := tendsto_semigroup_closedWindow_of_prefixLimit p' a' v hapos hav hA' hvlim
    rw [hFA,sub_zero] at H
    exact H
  have hLow : B<3/2 := by
    by_contra! hB
    have hs := SelectedLimit_of_tendsto b (hsrc.mono (fun _ hi => hi.included _ hi.max_mem)) hB'
    exact no_selected_high_early p' n' A hNO hdv hN' hT hz hAh hbad B hB hBV hs
  exact threeLayer_close_of_low_early_section p' n' a' b hNO hdv hN' hA' hB' hmass hsrc
    hg hκ hspan hA0 hAcap hAtail hT hz rfl hLow hbad

end JSP000299.S8
