import JSP000299.Certificates.CentralGridCover
import JSP000299.Certificates.CentralEnhancedFour
import JSP000299.CentralDenseCompleteRealized
import JSP000299.CentralEarlyExtract

open Filter Topology
namespace JSP000299.Certificates
open CentralTyped

local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

private theorem special_cases {i j : ℕ} (h : (i,j)∈specialCells) :
    (i=132 ∧ j=149) ∨ CentralEnhanced.InFour i j ∨
      (134 ≤ i ∧ i ≤ 135 ∧ 148 ≤ j ∧ j ≤ 149) := by
  simp only [specialCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  unfold CentralEnhanced.InFour
  rcases h with h|h|h|h|h|h|h|h|h <;> omega

def CentralBoxCoverage : Prop :=
  ∀ a m : ℕ, 124≤a → a<144 → 144≤m → m<220 → Possible a m →
    (∀ {F : ℝ→ℝ},Profile (coarseRect a m) F→F C₀≤1) ∨
    (∀ {F : ℝ→ℝ},Profile (fineRect a m) F→F C₀≤1) ∨
    (a,m)∈specialCells

/-- Every possible actual four-layer limiting profile reaches one of the
certified central cells. Neither the early limiting maximum nor a
lattice-point location assumption is imposed on the originating sequence. -/
theorem central_four_of_coverage
    (coverage : CentralBoxCoverage)
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ}
    (hAR : 101/117≤A ∧ A<1)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i ∧ a i∈S i ∧ ∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    F C₀≤1 := by
  by_contra! hex
  have hamem := ha.mono (fun _ H=>H.2.1)
  have hmin := ha.mono (fun _ H=>H.2.2)
  obtain ⟨φ,m,M,hφ,hM0,hM1,hGap,hMem,hmax,hM⟩ :=
    exists_centralEarlyMax_of_excess p n a hAR.1 hAR.2.le hex hn hd hamem hmin hN hA
  let p' := RealizedPrefixLimit_on_subsequence p hφ
  let n' := n ∘ φ
  let a' := a ∘ φ
  have Hi := hφ.tendsto_atTop
  have hn' := Hi.eventually hn
  have hd' (d : ℕ) (h : 0<d) := Hi.eventually (hd d h)
  have ha' := Hi.eventually hamem
  have hmin' := Hi.eventually hmin
  have hN' := hN.comp Hi
  have hA' := hA.comp Hi
  have hA0 : C₀/5≤A := by linarith only [hAR.1]
  have hPos : 0<A := by linarith only [hAR.1]
  have hMp : 0<M := by linarith only [hM0]
  have geom := centralEarlyGeometry_of_original p' n' a' m hA0 hAR.2.le hMp.le hex
    hn' hd' ha' hmin' hmax hN' hA' hM
  obtain ⟨hmono,hpos,hunit⟩ := realized_standard_prefix_bounds p'
  have hcap (t : ℝ) (ht : t≤C₀) : F t≤C₀ := by
    have hx := hunit 0 C₀ (by norm_num)
    rw [p'.vanish 0 le_rfl,sub_zero,sub_zero] at hx
    exact (hmono ht).trans hx
  let actual (s : Rect) (hb : InBox s A M) : Profile s F :=
    ⟨A,M,hb.1,hb.2,hmono,hpos,hcap,hunit,realized_prefix_vanish_to_least p' a' hmin' hA',
      geom.beforeTop,geom.gapThree,geom.gapTwo,
      by simp only [Rect.w,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one];
         exact max_le (hpos _) ((sub_le_sub_left hb.1.2 1).trans geom.early),
      JSP000299.certificate_trueAperyModulus_combination p' n' a' m hPos hMp
        hn' hd' ha' hMem hN' hA' hM⟩
  obtain ⟨i,j,hi₀,hi₁,hj₀,hj₁,hF,hC,hPossible⟩ :=
    find_central_boxes hAR.1 hAR.2 hM0 hM1 hGap
  rcases coverage i j hi₀ hi₁ hj₀ hj₁ hPossible with hc|hf|hs
  · exact (not_lt_of_ge (hc (actual (coarseRect i j) hC))) hex
  · exact (not_lt_of_ge (hf (actual (fineRect i j) hF))) hex
  have haBox : (i:ℝ)/144≤A ∧ A≤((i:ℝ)+1)/144 := by
    simpa [fineRect,Rect.a0,Rect.a1,Rect.q,Rat.cast_div,Rat.cast_add] using hF.1
  have hmBox : (j:ℝ)/144≤M ∧ M≤((j:ℝ)+1)/144 := by
    simpa [fineRect,Rect.m0,Rect.m1,Rect.q,Rat.cast_div,Rat.cast_add] using hF.2
  rcases special_cases hs with ⟨hI,hJ⟩|hh|⟨hI,hI',hJ,hJ'⟩
  · subst i j
    exact CentralEnhanced.excluded_132_149_no_excess_realized p' n' a' m (by norm_num at haBox ⊢; exact haBox) (by norm_num at hmBox ⊢; exact hmBox) hex
      hn' hd' ha' hMem hmin' hmax hN' hA' hM
  · exact CentralEnhanced.four_no_excess_realized hh p' n' a' m (by norm_num at haBox ⊢; exact haBox) (by norm_num at hmBox ⊢; exact hmBox) hex
      hn' hd' ha' hMem hmin' hmax hN' hA' hM
  · have u : (134:ℝ) ≤ (i:ℝ) := by exact_mod_cast hI
    have v : (i:ℝ)≤135 := by exact_mod_cast hI'
    have w : (148:ℝ) ≤ (j:ℝ) := by exact_mod_cast hJ
    have z : (j:ℝ)≤149 := by exact_mod_cast hJ'
    exact (not_lt_of_ge (CentralDense.complete_low_neighborhood_realized p' a' m n'
      (by linarith only [u,haBox.1]) (by linarith only [v,haBox.2])
      (by linarith only [w,hmBox.1]) (by linarith only [z,hmBox.2])
      hA' hM hN' hn' hd' ha' hMem hmin' hmax)) hex

#print axioms central_four_of_coverage

end JSP000299.Certificates
