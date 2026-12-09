import JSP000299.S8.ThreeLayerGeometry
import JSP000299.Certificates.CentralReflectionLimit
import JSP000299.LevActualShiftObstruction

open Filter Topology
open scoped Classical

namespace JSP000299.S8
open Certificates

private theorem selected_rankOne_lev_gap
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {P : ℕ→Finset ℕ}
    (n a b : ℕ→ℕ) {A B w x : ℝ} (j k : ℕ) (hj : 2≤j) (hk : 0<k)
    (hr : Tendsto r atTop atTop) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hP : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 1)
    (hA0 : 0≤A) (hspan : w≤B-A)
    (hl : leftEnd A (B-A) w j k < x) (hu : x < rightEnd A (B-A) w j k) :
    ¬SelectedLimit S r x := by
  rintro ⟨φ,y,hφ,hym,hY⟩
  have hf := hφ.tendsto_atTop
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hcl := (div_lt_iff₀ hkr).mp hl
  have hcu := (lt_div_iff₀ hkr).mp hu
  have hN0 : targetR=10 := rfl
  have hjA : 0≤(j:ℝ)*A := mul_nonneg (Nat.cast_nonneg j) hA0
  have hlim : (k:ℝ)*x<targetR := by linarith only [hcu,hspan,hjA,hN0]
  have H := lev_actual_shift_obstruction (S:=S ∘ φ) (P:=P ∘ φ) (a ∘ φ) (b ∘ φ) (n ∘ φ)
    y j k 1 1 (by simpa only [mul_one] using hj) (hr.comp hf)
    (hA.comp hf) (hB.comp hf) (hN.comp hf) hY (hw.comp hf) (hf.eventually hP)
    (hf.eventually hn) hym (Eventually.of_forall (fun _ => by simp)) hlim
  norm_num at H
  rcases H with H|H
  · linarith only [hcu,H,hN0]
  · linarith only [hcl,H,hN0]

private theorem twice_selected_tendsto
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {a : ℕ→ℕ} {A : ℝ}
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    (∀ᶠ i in atTop, a i+a i∈S i) ∧
    Tendsto (fun i => ((a i+a i:ℕ):ℝ)/r i) atTop (𝓝 (2*A)) := by
  refine ⟨ha.mono (fun i hi => (S i).add_mem hi hi),?_⟩
  have H := hA.add hA
  rw [show A+A=2*A by ring] at H
  simpa only [Nat.cast_add,add_div] using H

/-- With a genuine dense early window, the two forbidden interval chains
and disjoint anchored reflections bound every point above the middle window.
The proof permits the small optional gap; no positive mass is discarded. -/
theorem threeLayer_true_partition
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {P : ℕ→Finset ℕ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n a b : ℕ→ℕ) {A B w : ℝ}
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hP : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 1)
    (hG : ThreeLayerGeometry A (B-A) w)
    (hgap : ∀ t, gapD A≤t → t≤3 → ¬SelectedLimit S r t)
    (hEarly : F (capR-2*A)=w) (hbad : 1<F capR) : False := by
  let L := B-A
  let d := L-w
  let U := middleLeft A L w
  let D := gapD A
  let V₀ := capR-2*A
  let ℓ := leftEnd A L w
  let R := rightEnd A L w
  let T₀ := R 3 2
  let T₁ := max T₀ (ℓ 5 1)
  let H := R 5 1
  let Q := 5-A
  let K := 3*A+2*d
  have hC : capR=59/14 := rfl
  have h10 : targetR=10 := rfl
  have hL := threeLayer_layout hG
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p
  have ha0 : 0≤A := by linarith only [hG.above]
  have h0 : 0≤V₀ := by dsimp only [V₀]; linarith only [hC,hG.below]
  have hUabove : V₀<U := hL.earlyRight
  have hMid : U<D := hL.middleLength
  have hU0 : 0<U := h0.trans_lt hUabove
  have hD0 : 0≤D := hU0.le.trans hMid.le
  have hT0 : 0≤T₀ := by have H' : 3<T₀ := hL.highOverlap; linarith only [H']
  have hHL : H≤Q := hL.reflectionLeft
  have hRnorm : H=10-5*A-2*d := by
    norm_num [H,R,rightEnd,d,L]
  have hQK : Q≤K := by dsimp only [Q,K] at *; linarith only [hHL,hRnorm]
  have hKC : K<capR := hL.reflectionRight
  have hH0 : 0≤H := hT0.trans hL.highBefore.le
  have hC1 : F U=F V₀ := by
    apply profile_constant_of_no_selected_open p h0 hL.earlyRight.le
    intro t ht0 ht1
    have hleft : ℓ 5 2 < V₀ := hL.earlyLeft
    have hm1 : ℓ 6 1 < R 5 2 := hL.earlyOverlap1
    have hm2 : ℓ 4 2 < R 6 1 := hL.earlyOverlap2
    have hR : R 4 2=U := by dsimp only [R,U,rightEnd,middleLeft]; norm_num; ring
    by_cases h1 : t<R 5 2
    · exact selected_rankOne_lev_gap n a b 5 2 (by decide) (by decide)
        p.scaleTop hn hN hA hB hw hP ha0 hG.span (hleft.trans ht0) h1
    by_cases h2 : t<R 6 1
    · exact selected_rankOne_lev_gap n a b 6 1 (by decide) (by decide)
        p.scaleTop hn hN hA hB hw hP ha0 hG.span
        (hm1.trans_le (le_of_not_gt h1)) h2
    · have HR : t<rightEnd A (B-A) w 4 2 := by
        change t<R 4 2
        rw [hR]
        exact ht1
      exact selected_rankOne_lev_gap n a b 4 2 (by decide) (by decide)
        p.scaleTop hn hN hA hB hw hP ha0 hG.span
        (hm2.trans_le (le_of_not_gt h2)) HR
  have hC2 : F T₀=F D := by
    have ht : D≤T₀ := hL.gapFits.trans hL.highOverlap.le
    apply profile_constant_of_no_selected_open p hD0 ht
    intro t hd ht0
    by_cases ht3 : t≤3
    · exact hgap t hd.le ht3
    · exact selected_rankOne_lev_gap n a b 3 2 (by decide) (by decide)
        p.scaleTop hn hN hA hB hw hP ha0 hG.span
        (hL.highLeft.trans (lt_of_not_ge ht3)) ht0
  have hC3 : F H=F T₁ := by
    have ht : T₁≤H := max_le hL.highBefore.le hL.lastWidth.le
    apply profile_constant_of_no_selected_open p (hT0.trans (le_max_left _ _)) ht
    intro t h₁ h₂
    exact selected_rankOne_lev_gap n a b 5 1 (by decide) (by decide)
      p.scaleTop hn hN hA hB hw hP ha0 hG.span ((le_max_right _ _).trans_lt h₁) h₂
  obtain ⟨haa,hat⟩ := twice_selected_tendsto
    (hP.mono (fun _ hh => hh.included _ hh.min_mem)) hA
  obtain ⟨hbb,hbt⟩ := twice_selected_tendsto
    (hP.mono (fun _ hh => hh.included _ hh.max_mem)) hB
  have hcharge1 : F K-F H≤K-Q := by
    rcases hQK.lt_or_eq with hwidth|heq
    · have HH := realized_anchored_reflection p n (fun i => a i+a i)
        (lo:=Q) (hi:=K) (u:=H) (v:=Q)
        (hH0.trans hHL) hwidth hH0 hHL
        (by dsimp only [Q]; linarith only [h10])
        (by dsimp only [K]; linarith only [h10,hRnorm])
        hN hat haa hn
      linarith only [HH]
    · have h' : H=Q := by dsimp only [K,Q] at *; linarith only [heq,hRnorm]
      rw [←heq,h']
      simp
  have hcharge2 : (F capR-F K)+(F T₁-F T₀)≤capR-K := by
    by_cases hgap' : ℓ 5 1≤T₀
    · have he : T₁=T₀ := max_eq_left hgap'
      rw [he,sub_self,add_zero]
      exact hu K capR hKC.le
    · have hgap'' : T₀<ℓ 5 1 := lt_of_not_ge hgap'
      have he : T₁=ℓ 5 1 := max_eq_right hgap''.le
      rw [he]
      exact realized_anchored_reflection p n (fun i => b i+b i)
        (lo:=K) (hi:=capR) (u:=T₀) (v:=ℓ 5 1)
        (hH0.trans (hHL.trans hQK)) hKC hT0 hgap''.le
        (by
          rw [h10]
          have H' := hL.chargeLow
          rwa [show A+(B-A)=B by ring] at H')
        (by
          rw [h10]
          have H' := hL.chargeHigh
          rwa [show A+(B-A)=B by ring] at H')
        hN hbt hbb hn
  let m := F D-F U
  have hv : (F capR-F H)+(F T₁-F T₀)≤capR-5+A := by
    dsimp only [Q] at hcharge1
    linarith only [hcharge1,hcharge2]
  have hFB : F U=w := hC1.trans hEarly
  have hmass : 6-capR-A-w<m := by
    dsimp only [m]
    linarith only [hv,hC2,hC3,hFB,hbad]
  have hm0 : 0<m := by
    have hs : w≤L := hG.span
    have hs' : L≤135/56-7*A/4 := hG.lowOnly
    have hAbove : 17/14≤A := hG.above
    linarith only [hmass,hs,hs',hAbove,hC]
  obtain ⟨φ,u,v,X,Y,g,κ,hφ,hX0,hY1,hg,hk,hMspan,hX,hY,hM,hSrc⟩ :=
    exists_realized_lev_internal_window p (U:=U) (V:=D) hU0 hL.middleLength
      (by dsimp only [m] at hm0; linarith only [hm0])
  have hf := hφ.tendsto_atTop
  have hcent := threeLayer_centered_two_sections
    (S:=S ∘ φ) (r:=r ∘ φ) (P:=P ∘ φ)
    (n ∘ φ) (a ∘ φ) (b ∘ φ) u v
    (p.scaleTop.comp hf) (hf.eventually hn) (hN.comp hf)
    (hA.comp hf) (hB.comp hf) (hw.comp hf) (hf.eventually hP)
    hX hY hM hSrc hg hk hMspan hG.above hG.below hG.mass hG.span hG.lowOnly hX0 hY1 hmass
  linarith only [hcent,hmass]

end JSP000299.S8
