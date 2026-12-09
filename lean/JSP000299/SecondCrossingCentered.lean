import JSP000299.SecondCrossingThreeLayers
import JSP000299.CompletePhysicalIntervals
import JSP000299.LevWindowExtract

open Filter Topology
open scoped Classical

namespace JSP000299.SecondCrossing
open Certificates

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

/-- Centered three-band rigidity for the genuine normalized profile
at 921/3080. Every mixed interval is first filled by actual integers. -/
theorem centered_bands_close : CenteredBandsObligation := by
  intro S P r F p n a b A B w s t u hn hN ha hb hw hP
    hAlo hAhi hwlo hwhi hspanP hΔP h10 h11 hs ht hu hst hMw huC hHw hsum hbad
  let C := capR
  let N := targetR
  let m := F t-F s
  let v := F C-F u
  have hC : C=307/55 := rfl
  have hT : N=56/3 := rfl
  have hwN : 0<w := by linarith only [hwlo]
  obtain ⟨_,_,hunit⟩ := realized_standard_prefix_bounds p
  have hmU : m≤2/5 := (hunit s t hst.le).trans hMw
  have hvU : v≤17/33 := (hunit u C huC.le).trans hHw
  have hm : 31/100<m := by change F C=w+m+v at hsum; linarith only [hwhi,hvU,hsum,hbad]
  have hv : 17/40<v := by change F C=w+m+v at hsum; linarith only [hwhi,hmU,hsum,hbad]
  obtain ⟨φ,am,bm,M₀,M₁,gm,km,hφ,hM₀,hM₁,hgm,hkm,hMspan,ham,hbm,hMmass,hMsrc⟩ :=
    exists_realized_lev_internal_window p (U:=s) (V:=t)
      (by linarith only [hs]) hst (by dsimp only [m] at hm; linarith only [hm])
  have hφ' := hφ.tendsto_atTop
  let S₁ := S ∘ φ
  let r₁ := r ∘ φ
  have p₁ : RealizedPrefixLimit S₁ r₁ F := RealizedPrefixLimit_on_subsequence p hφ
  obtain ⟨ψ,ah,bh,H₀,H₁,gh,kh,hψ,hH₀,hH₁,hgh,hkh,hHspan,hah,hbh,hHmass,hHsrc⟩ :=
    exists_realized_lev_internal_window p₁ (U:=u) (V:=C)
      (by linarith only [hu]) huC (by dsimp only [v] at hv; linarith only [hv])
  have hψ' := hψ.tendsto_atTop
  let ρ := φ ∘ ψ
  have hρ := hφ.comp hψ
  have hρ' := hρ.tendsto_atTop
  let Q := S ∘ ρ
  let R := r ∘ ρ
  let n' := n ∘ ρ
  let a' := a ∘ ρ
  let b' := b ∘ ρ
  let P' := P ∘ ρ
  let aM := am ∘ ψ
  let bM := bm ∘ ψ
  let M (i : ℕ) := (Finset.Icc ⌊s*R i⌋₊ ⌊t*R i⌋₊).filter (·∈Q i)
  let H (i : ℕ) := (Finset.Icc ⌊u*R i⌋₊ ⌊C*R i⌋₊).filter (·∈Q i)
  have hR : Tendsto R atTop atTop := p.scaleTop.comp hρ'
  have hNt : Tendsto (fun i => (n' i:ℝ)/R i) atTop (𝓝 N) := hN.comp hρ'
  have hn' : ∀ᶠ i in atTop, n' i∉Q i := hρ'.eventually hn
  have hAt : Tendsto (fun i => (a' i:ℝ)/R i) atTop (𝓝 A) := ha.comp hρ'
  have hBt : Tendsto (fun i => (b' i:ℝ)/R i) atTop (𝓝 B) := hb.comp hρ'
  have hWt : Tendsto (fun i => ((P' i).card:ℝ)/R i) atTop (𝓝 w) := hw.comp hρ'
  have hPs : ∀ᶠ i in atTop, LevProfileSection (Q i) (P' i) (a' i) (b' i) 1 1 := hρ'.eventually hP
  have hM₀t : Tendsto (fun i => (aM i:ℝ)/R i) atTop (𝓝 M₀) := ham.comp hψ'
  have hM₁t : Tendsto (fun i => (bM i:ℝ)/R i) atTop (𝓝 M₁) := hbm.comp hψ'
  have hMt : Tendsto (fun i => ((M i).card:ℝ)/R i) atTop (𝓝 m) := hMmass.comp hψ'
  have hMs : ∀ᶠ i in atTop, LevProfileSection (Q i) (M i) (aM i) (bM i) gm km :=
    hψ'.eventually hMsrc
  have hH₀t : Tendsto (fun i => (ah i:ℝ)/R i) atTop (𝓝 H₀) := hah
  have hH₁t : Tendsto (fun i => (bh i:ℝ)/R i) atTop (𝓝 H₁) := hbh
  have hHt : Tendsto (fun i => ((H i).card:ℝ)/R i) atTop (𝓝 v) := hHmass
  have hHs : ∀ᶠ i in atTop, LevProfileSection (Q i) (H i) (ah i) (bh i) gh kh := hHsrc
  change (gm:ℝ)*(km:ℝ)*m≤M₁-M₀ at hMspan
  change (gh:ℝ)*(kh:ℝ)*v≤H₁-H₀ at hHspan
  have hMr := rank_one_from_span gm km hgm hkm (by linarith only [hm]) hMspan
    (by linarith only [hM₀,hM₁,hMw,hm])
  rw [hMr.1,hMr.2] at hMs hMspan
  have hHr := rank_one_from_span gh kh hgh hkh (by linarith only [hv]) hHspan
    (by linarith only [hH₀,hH₁,hHw,hv])
  rw [hHr.1,hHr.2] at hHs hHspan
  norm_num at hMspan hHspan
  let dp := B-A-w
  let dm := M₁-M₀-m
  let dh := H₁-H₀-v
  have hp0 : 0≤dp := by dsimp only [dp]; linarith only [hspanP]
  have hm0 : 0≤dm := by dsimp only [dm]; linarith only [hMspan]
  have hh0 : 0≤dh := by dsimp only [dh]; linarith only [hHspan]
  have hpH : dp≤1/39 := hΔP
  have hmH : dm<9/100 := by
    change F C=w+m+v at hsum
    dsimp only [dm]
    linarith only [hM₀,hM₁,hMw,hwhi,hvU,hsum,hbad]
  have hhH : dh<9/100 := by
    change F C=w+m+v at hsum
    dsimp only [dh]
    linarith only [hH₀,hH₁,hHw,hwhi,hmU,hsum,hbad]
  have hMM : 33/10≤M₀ := hs.trans hM₀
  have hMM' : M₁≤34/9 := hM₁.trans ht
  have hHH : 76/15≤H₀ := hu.trans hH₀
  let pminus := A+dp/2
  let pplus := B-dp/2
  let mminus := M₀+dm/2
  let mplus := M₁-dm/2
  let hminus := H₀+dh/2
  let hplus := H₁-dh/2
  have pUp : pplus≤N/10 := by dsimp only [pplus,dp]; linarith only [h10,hp0]
  have hUp : hplus≤C := by dsimp only [hplus]; linarith only [hH₁,hh0]
  have mUp : mplus≤N/5 := by
    have H5 := rankOne_lev_physicalInterval 5 (by decide) hR hM₀t hM₁t hMt hMs
      (by norm_num; linarith only [hMM,hm0])
      (by norm_num; dsimp only [dm] at hm0 hmH; linarith only [hMM,hmH,hMspan,hm])
    change CompletePhysicalInterval Q R (5*M₀+2*dm) (5*M₁-2*dm) at H5
    by_contra! hx
    have hh : N<5*M₁-2*dm := by dsimp only [mplus] at hx; linarith only [hx,hm0]
    have HH := H5.avoid n' hR hn' hNt hh
    dsimp only [dm] at hm0 HH
    linarith only [HH,hT,hMM',hm,hm0]
  have Hp5 := rankOne_lev_physicalInterval 5 (by decide) hR hAt hBt hWt hPs
    (by norm_num; linarith only [hAlo,hp0])
    (by norm_num; linarith only [hspanP,hAlo,hwlo,hpH])
  change CompletePhysicalInterval Q R (5*A+2*dp) (5*B-2*dp) at Hp5
  have Hm4 := rankOne_lev_physicalInterval 4 (by decide) hR hM₀t hM₁t hMt hMs
    (by norm_num; linarith only [hMM,hm0])
    (by norm_num; linarith only [hMM,hMspan,hm,hmH])
  change CompletePhysicalInterval Q R (4*M₀+2*dm) (4*M₁-2*dm) at Hm4
  have H4MH := Hm4.add_lev_section hR hH₀t hH₁t hHt hHs
    (by dsimp only [dm,dh] at *; linarith only [hm,hhH])
  have H4MH' := H4MH.avoid n' hR hn' hNt
    (by dsimp only [dm] at *; linarith only [hT,hMM,hHH,hm,hv,hMspan,hHspan,hh0])
  have r1 : N≤4*mminus+hminus := by
    dsimp only [mminus,hminus]
    linarith only [H4MH',hh0]
  have H5PH := Hp5.add_lev_section hR hH₀t hH₁t hHt hHs
    (by dsimp only [dp,dh] at *; linarith only [hwlo,hp0,hhH])
  have H5PHH := H5PH.add_lev_section hR hH₀t hH₁t hHt hHs
    (by dsimp only [dp,dh] at *; linarith only [hwlo,hp0,hv])
  have H5PHH' := H5PHH.avoid n' hR hn' hNt
    (by dsimp only [dp,dh] at *; linarith only [hT,hAlo,hwlo,hspanP,hHH,hHspan,hv])
  have r3 : N≤5*pminus+2*hminus := by
    dsimp only [pminus,hminus]
    linarith only [H5PHH',hp0,hh0]
  have r2 : N≤pminus+2*mminus+2*hminus := by
    by_cases hle : dm≤dh
    · have Hm2 := pair_physicalInterval hR hM₀t hM₁t hMt hMs
        (by linarith only [hMspan,hm,hmH]) (by linarith only [hMM,hMspan,hm,hmH])
      change CompletePhysicalInterval Q R (2*M₀+2*dm) (2*M₁-2*dm) at Hm2
      have HH1 := Hm2.add_lev_section hR hH₀t hH₁t hHt hHs
        (by dsimp only [dm,dh] at *; linarith only [hm,hmH,hhH])
      have HH2 := HH1.add_lev_section hR hH₀t hH₁t hHt hHs
        (by dsimp only [dm,dh] at *; linarith only [hm,hmH,hv])
      have HHP := HH2.add_lev_section hR hAt hBt hWt hPs
        (by dsimp only [dm,dp] at *; linarith only [hm,hmH,hHspan,hv,hpH])
      have HH := HHP.avoid n' hR hn' hNt
        (by dsimp only [dm] at *; linarith only [hT,hMM,hm,hHH,hHspan,hv,hAlo,hspanP,hwlo])
      dsimp only [pminus,mminus,hminus]
      linarith only [HH,hle,hp0]
    · have Hh2 := pair_physicalInterval hR hH₀t hH₁t hHt hHs
        (by linarith only [hHspan,hv,hhH]) (by linarith only [hHH,hHspan,hv,hhH])
      change CompletePhysicalInterval Q R (2*H₀+2*dh) (2*H₁-2*dh) at Hh2
      have HM1 := Hh2.add_lev_section hR hM₀t hM₁t hMt hMs
        (by dsimp only [dm,dh] at *; linarith only [hv,hhH,hmH])
      have HM2 := HM1.add_lev_section hR hM₀t hM₁t hMt hMs
        (by dsimp only [dm,dh] at *; linarith only [hv,hhH,hm])
      have HMP := HM2.add_lev_section hR hAt hBt hWt hPs
        (by dsimp only [dh,dp] at *; linarith only [hv,hhH,hMspan,hm,hpH])
      have HH := HMP.avoid n' hR hn' hNt
        (by dsimp only [dh] at *; linarith only [hT,hMM,hMspan,hm,hHH,hv,hAlo,hspanP,hwlo])
      dsimp only [pminus,mminus,hminus]
      linarith only [HH,lt_of_not_ge hle,hp0]
  have hbudget : 6*N/11≤pminus+mminus+hminus := by linarith only [r1,r2,r3]
  have H : w+m+v=pplus+mplus+hplus-(pminus+mminus+hminus) := by
    dsimp only [pplus,mplus,hplus,pminus,mminus,hminus,dp,dm,dh]
    ring
  change F C=w+m+v at hsum
  linarith only [H,hsum,hC,hT,hbudget,pUp,mUp,hUp,hbad]

end JSP000299.SecondCrossing
