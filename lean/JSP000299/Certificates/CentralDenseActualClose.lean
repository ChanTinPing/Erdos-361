import JSP000299.Certificates.CentralDenseNominalLimits
import JSP000299.Certificates.CentralDenseGapLimits

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem actual_dense_upper_of_location
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (haL : C₀/5≤A) (haU : A≤17/18) (hmL : 1≤M)
    (hex : 1<F C₀)
    (loc : Location A M (F (C₀-3*A))) (rank : CentralEarlyRankOne S scale F a m A)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hnlim : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hA : ∀ᶠ i in atTop, a i∈S i) (hM : ∀ᶠ i in atTop, m i∈S i)
    (hMin : ∀ᶠ i in atTop, ∀ x∈S i, 0<x → a i≤x)
    (hMax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x∈S i, x≤centralEarlyCap scale a i → x≤m i) :
    F C₀≤1 := by
  let W := F (C₀-3*A)
  let D := earlyHoles A M W
  let d := actualDenseHoles S scale a m
  let c (i : ℕ) := ⌊C₀*scale i⌋₊
  obtain ⟨hd,hFold⟩ := actual_dense_core_sequence p a m rank ha hm
  have hc : Tendsto (fun i => (c i:ℝ)/scale i) atTop (𝓝 C₀) :=
    JSP000299.tendsto_floor_mul_div scale p.scaleTop C₀ (by norm_num)
  have cov := actual_dense_covered_anchors p a m n loc rank haL haU hmL
    ha hm hnlim hn hA hM hMin (hMax.mono (fun _ H => H.2))
  have hNom := four_nominal_window_limits loc (rfl : D=earlyHoles A M W) hmL
    p.scaleTop ha hm hnlim hc hd
  have hBand := later_core_width_eventually loc (rfl : D=earlyHoles A M W) haU hmL
    p.scaleTop ha hm hnlim hc hd
  have hWidths := four_width_limit hNom
  have hEps := loc.excess_budget.2
  have hDb := loc.hole_budget
  have hD : D<16/1000 := by linarith only [hEps,hDb]
  have hW : 93/1000<W := by linarith only [hEps]
  have hBudget := outer_band_budget loc
  have hBudgetW : outerTotalWidth A M D<1183/1000 := by linarith only [hBudget.1,hEps]
  have hGap := actualGap_eventually_small loc p.scaleTop ha hm hnlim hc hd
  have hF := (p.moving c C₀ hc).eventually (lt_mem_nhds hex)
  have hInv : Tendsto (fun i => (5:ℝ)/scale i) atTop (𝓝 (0:ℝ)) := by
    have h := tendsto_inv_atTop_zero.comp p.scaleTop
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using h.const_mul (5:ℝ)
  have hTwo : Tendsto (fun i => 2*((d i:ℝ)/scale i)) atTop (𝓝 (2*D)) := hd.const_mul 2
  have hSix : Tendsto (fun i => 6*((m i:ℝ)/scale i)) atTop (𝓝 (6*M)) := hm.const_mul 6
  have hDSmall := hTwo.eventually_lt hSix (by linarith only [hD,hmL] : 2*D<6*M)
  have hLeft := (ha.const_mul (9:ℝ) |>.add_const (108/1000)).eventually_lt hnlim
    (by linarith only [haU] : 9*A+108/1000<N₀)
  have hEnd := true_coreEnd_limit p.scaleTop hm hd 4
    (by linarith only [hD,hmL] : 2*D<(4:ℝ)*M)
  have hEnd' := normalized_nat_min p.scaleTop hc hEnd
  have hrL : N₀+108/1000<6*M+min C₀ (4*M-2*D) := by
    have hM' := hBudget.2.2.2.1
    rcases le_total C₀ (4*M-2*D) with h|h
    · rw [min_eq_left h]
      linarith only [hmL]
    · rw [min_eq_right h]
      linarith only [hmL,hD,hM',hEps]
  have hRight := (hnlim.add_const (108/1000)).eventually_lt (hSix.add hEnd') hrL
  apply cap_upper_of_eventual_dense_packet p n hnlim
  filter_upwards [cov,hFold,hBand,hGap,hF,hInv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000)),
    hd.eventually (gt_mem_nhds hD),rank.mass.eventually (lt_mem_nhds hW),
    hWidths.eventually (gt_mem_nhds hBudgetW),hDSmall,hLeft,hRight,hn,hM,hMax,rank.finite,
    p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hFi hBi hGi hEx hIi hDi hWi hWdi hSi hLi hRi hni hmi hMxi hRank hp
  obtain ⟨hCov,hL,hR,h9,h10⟩ := hi
  have hFirst := selectedFourBands_first_eq_early (S := S) (scale := scale) (a := a)
    (m := m) (n := n) i (c i) (d i) hMxi.1 hMxi.2
  have hCP (j : Fin 4) (hj : j≠0) := (hBi j hj).1.le
  have hCoMass (j : Fin 4) (hj : j≠0) :
      149/1000<((selectedFourBands (S i) (a i) (m i) (n i) (c i) (d i) j).card:ℝ)/scale i := by
    let l := coreStart (a i) (d i) (j.val+1)
    let r := min (fourHi (m i) (n i) (c i) (d i) j) (coreEnd (m i) (d i) (j.val+1))
    have hh := selectedFourBands_core_count (S i) (cap := c i) h10.le hFi j hj
    have hh' : r≤(selectedFourBands (S i) (a i) (m i) (n i) (c i) (d i) j).card+l := by
      change r+1-l≤(selectedFourBands (S i) (a i) (m i) (n i) (c i) (d i) j).card at hh
      omega
    have hc' : (r:ℝ)-(l:ℝ)≤((selectedFourBands (S i) (a i) (m i) (n i) (c i) (d i) j).card:ℝ) := by
      have hcr : (r:ℝ)≤((selectedFourBands (S i) (a i) (m i) (n i) (c i) (d i) j).card:ℝ)+(l:ℝ) := by
        exact_mod_cast hh'
      linarith only [hcr]
    exact (hBi j hj).2.trans_le (div_le_div_of_nonneg_right hc' hp.le)
  have hs : 2*d i≤6*m i := by
    have h' : ((2*d i:ℕ):ℝ)/scale i<((6*m i:ℕ):ℝ)/scale i := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hSi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hp).1 h').le
  have hL' : ((9*a i:ℕ):ℝ)/scale i+108/1000≤(n i:ℝ)/scale i := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hLi.le
  have hR' : (n i:ℝ)/scale i+108/1000≤((6*m i+min (c i) (coreEnd (m i) (d i) 4):ℕ):ℝ)/scale i := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc] using hRi.le
  exact finite_packet_from_real_anchors (S i) hp hIi.le hRank.2.2.2.1.le hmi hni
    h9.le h10.le hs hFi hL hR hCP hCov hGi (by rw [hFirst]; exact hWi) hCoMass
    (by rw [hFirst]; rfl) hDi hWdi hEx hL' hR'

/-- The complete near-equality branch, starting with actual half-line
semigroups and their genuine limiting generator data. It asks for no
auxiliary four-band or mixed-sum hypotheses. -/
theorem actual_dense_rules_out_excess
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (haL : C₀/5≤A) (haU : A≤17/18) (hmL : 1≤M) (hmU : M≤150/144)
    (hdense : (14:ℝ)/135-1/110≤F (C₀-3*A))
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hnlim : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hA : ∀ᶠ i in atTop, a i∈S i) (hM : ∀ᶠ i in atTop, m i∈S i)
    (hMin : ∀ᶠ i in atTop, ∀ x∈S i, 0<x → a i≤x)
    (hMax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x∈S i, x≤centralEarlyCap scale a i → x≤m i) :
    F C₀≤1 := by
  by_contra! hex
  obtain ⟨loc,_⟩ := actual_four_bands p a m n haL haU hmL hmU hex hdense
    ha hm hnlim hn hdeep hA hM hMin hMax
  obtain ⟨rank,_,_,_,_⟩ := central_sparse_rankOne_from_excess p a m n haL
    (by linarith only [haU]) hmL hmU hex ha hm hnlim hn hdeep hA hM hMin hMax
  exact (not_lt_of_ge (actual_dense_upper_of_location p a m n haL haU hmL hex loc rank
    ha hm hnlim hn hA hM hMin hMax)) hex

end JSP000299.Certificates.CentralDense
