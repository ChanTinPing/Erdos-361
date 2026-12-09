import JSP000299.S8.ThreeLayerSetup
import JSP000299.CompletePhysicalIntervals
import JSP000299.LevWindowExtract

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def middleLeft (A L w : ℝ) : ℝ := 5-2*A-(L-w)

private theorem rank_one_from_span (g κ : ℕ) {W L : ℝ}
    (hg : 0<g) (hk : 0<κ) (hW : 0<W)
    (hspan : (g:ℝ)*(κ:ℝ)*W≤L) (hden : L<2*W) : g=1 ∧ κ=1 := by
  have H : g*κ<2 := by
    by_contra! hc
    have hr : (2:ℝ)≤(g:ℝ)*(κ:ℝ) := by exact_mod_cast hc
    linarith only [hspan,hden,mul_le_mul_of_nonneg_right hr hW.le]
  have hp1 := Nat.le_mul_of_pos_right g hk
  have hp2 := Nat.le_mul_of_pos_left κ hg
  have H1 : g≤1 := by omega
  have H2 : κ≤1 := by omega
  omega

private theorem avoid_right
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {U V N : ℝ}
    (h : CompletePhysicalInterval S r U V) (n : ℕ→ℕ)
    (hr : Tendsto r atTop atTop) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N)) (hU : U<N) :
    V≤N := by
  by_contra! H
  exact not_lt_of_ge (h.avoid n hr hn hN H) hU

/-- All three centered upper ends reduce to one mixed interval argument.
The weaker common hole budgets suffice, so no case-dependent vertex/table
assumption is needed to form the actual integer mixed intervals. -/
theorem threeLayer_centered_two_sections
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ}
    {P M : ℕ→Finset ℕ} (n a b u v : ℕ→ℕ)
    {A B w U V m : ℝ} {g κ : ℕ}
    (hr : Tendsto r atTop atTop) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (hw : Tendsto (fun i => ((P i).card:ℝ)/r i) atTop (𝓝 w))
    (hP : ∀ᶠ i in atTop, LevProfileSection (S i) (P i) (a i) (b i) 1 1)
    (hU : Tendsto (fun i => (u i:ℝ)/r i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 V))
    (hm : Tendsto (fun i => ((M i).card:ℝ)/r i) atTop (𝓝 m))
    (hM : ∀ᶠ i in atTop, LevProfileSection (S i) (M i) (u i) (v i) g κ)
    (hg : 0<g) (hκ : 0<κ) (hMspan : (g:ℝ)*(κ:ℝ)*m≤V-U)
    (hA₀ : 17/14≤A) (hA₁ : A≤127/98)
    (hwm : 5/42<w) (hws : w≤B-A) (hPlow : B-A≤135/56-7*A/4)
    (hMl : middleLeft A (B-A) w≤U) (hMr : V≤gapD A)
    (hmass : 6-capR-A-w<m) :
    w+m+(capR-5+A)≤1 := by
  let C := capR
  let N := targetR
  let L := B-A
  let dp := L-w
  let dm := V-U-m
  let pminus := A+dp/2
  let pplus := B-dp/2
  let mminus := U+dm/2
  let mplus := V-dm/2
  have hc : C=59/14 := rfl
  have hn0 : N=10 := rfl
  change 6-C-A-w<m at hmass
  have hDl : 5-2*A-dp≤U := hMl
  have hDr : V≤135/28-3*A/2 := hMr
  have hw0 : 0<w := by linarith only [hwm]
  have hp0 : 0≤dp := by dsimp only [dp,L]; linarith only [hws]
  have hp1 : dp≤1/6 := by dsimp only [dp,L]; linarith only [hPlow,hwm,hA₀]
  have hm0 : 2/7<m := by linarith only [hmass,hc,hPlow,hws,hA₀]
  have hm1 : dm≤1/7 := by dsimp only [dm,dp,L] at *; linarith only [hmass,hc,hPlow,hDl,hDr,hA₀]
  have hrank := rank_one_from_span g κ hg hκ (by linarith only [hm0]) hMspan
    (by dsimp only [dm] at hm1; linarith only [hm1,hm0])
  rw [hrank.1,hrank.2] at hM hMspan
  norm_num at hMspan
  have hm2 : 0≤dm := by dsimp only [dm]; linarith only [hMspan]
  have hpminus : pminus≤4/3 := by dsimp only [pminus,dp,L]; linarith only [hPlow,hwm,hA₁]
  have hmminus : mminus≤11/4 := by
    dsimp only [mminus,dm] at *
    linarith only [hmass,hc,hPlow,hws,hDr,hm2,hA₀]
  have hu0 : 0<U := by linarith only [hDl,hp1,hA₁]
  have hMlarge : N<4*(U+m) := by
    dsimp only [dp,L] at hDl
    linarith only [hn0,hDl,hmass,hc,hPlow,hA₁]
  have H4 := rankOne_lev_physicalInterval 4 (by decide) hr hU hV hm hM
    (by norm_num; linarith only [hu0,hm2])
    (by norm_num; dsimp only [dm] at hm2; linarith only [hu0,hm0,hm2])
  change CompletePhysicalInterval S r (4*U+2*dm) (4*V-2*dm) at H4
  have hmlower : N/4≤mminus := by
    have H := H4.avoid n hr hn hN (by dsimp only [dm] at *; linarith only [hMlarge,hm2])
    dsimp only [mminus]
    linarith only [H]
  have Hp5 := rankOne_lev_physicalInterval 5 (by decide) hr hA hB hw hP
    (by norm_num; linarith only [hA₀,hp0])
    (by norm_num; linarith only [hA₀,hws,hwm])
  change CompletePhysicalInterval S r (5*A+2*dp) (5*B-2*dp) at Hp5
  have Hm3 := rankOne_lev_physicalInterval 3 (by decide) hr hU hV hm hM
    (by norm_num; linarith only [hu0,hm2])
    (by norm_num; dsimp only [dm] at hm2; linarith only [hu0,hm0,hm2])
  change CompletePhysicalInterval S r (3*U+2*dm) (3*V-2*dm) at Hm3
  have H13 := Hm3.add_lev_section hr hA hB hw hP
    (by dsimp only [dp,L,dm] at *; linarith only [hm0,hm1,hp1])
  have H51 := Hp5.add_lev_section hr hU hV hm hM
    (by dsimp only [dp,L,dm] at *; linarith only [hwm,hm1,hp0])
  have r13 : pplus+3*mplus+(dp-dm)/2≤N := by
    have hleft : (3*U+2*dm)+A<N := by
      dsimp only [pminus,mminus] at hpminus hmminus
      linarith only [hn0,hpminus,hmminus,hm1,hp0]
    have H := avoid_right H13 n hr hn hN hleft
    dsimp only [pplus,mplus]
    linarith only [H]
  have r51 : 5*pplus+mplus+(dp+dm)/2≤N := by
    have hleft : (5*A+2*dp)+U<N := by
      dsimp only [pminus,mminus] at hpminus hmminus
      linarith only [hn0,hpminus,hmminus,hp0,hm2]
    have H := avoid_right H51 n hr hn hN hleft
    dsimp only [pplus,mplus]
    linarith only [H]
  have hupper : pplus+mplus≤3*N/7 := by
    by_cases hcompare : dm≤3*dp
    · linarith only [r13,r51,hcompare]
    have hcompare' : 3*dp<dm := lt_of_not_ge hcompare
    have H2 := pair_physicalInterval hr hA hB hw hP
      (by dsimp only [dp,L,dm] at *; linarith only [hcompare',hm1,hwm])
      (by linarith only [hA₀,hwm])
    change CompletePhysicalInterval S r (2*A+2*dp) (2*B-2*dp) at H2
    have hpseed : dp<(2*B-2*dp)-(2*A+2*dp) := by
      dsimp only [dp,L] at *; linarith only [hcompare',hm1,hwm]
    have hmseed : dm<(2*B-2*dp)-(2*A+2*dp) := by
      dsimp only [dp,L] at *; linarith only [hcompare',hm1,hwm]
    have HP := H2.add_lev_section hr hA hB hw hP hpseed
    have HPM := HP.add_lev_section hr hU hV hm hM
      (by linarith only [hmseed,hws,hw0])
    have HPMM := HPM.add_lev_section hr hU hV hm hM
      (by linarith only [hmseed,hws,hw0,hm0,hMspan])
    have hleft : ((2*A+2*dp)+A)+U+U<N := by
      dsimp only [pminus,mminus] at hpminus hmminus
      linarith only [hn0,hpminus,hmminus,hp1,hm2]
    have H := avoid_right HPMM n hr hn hN hleft
    have r32 : 3*pplus+2*mplus+dm-dp/2≤N := by
      dsimp only [pplus,mplus]
      linarith only [H]
    linarith only [r13,r32,hcompare',hp0]
  have hmass2 : w+m=pplus+mplus-(pminus+mminus) := by
    dsimp only [pplus,mplus,pminus,mminus,dp,dm,L]
    ring
  have hpmin : A≤pminus := by dsimp only [pminus]; linarith only [hp0]
  change w+m+(C-5+A)≤1
  linarith only [hmass2,hc,hn0,hupper,hpmin,hmlower]

end JSP000299.S8
