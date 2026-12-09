import JSP000299.Certificates.CentralDenseWindowLimits
import JSP000299.Certificates.CentralDenseLocation

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def actualDenseHoles (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ)
    (a m : ℕ→ℕ) (i : ℕ) : ℕ := physicalHoles (centralEarlyWindow S scale a i) (a i) (m i)

private theorem aligned_limit_strict
    {scale : ℕ→ℝ} {f g : ℕ→ℕ} {F G : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hf : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F))
    (hg : Tendsto (fun i => (g i:ℝ)/scale i) atTop (𝓝 G)) (hFG : F<G) :
    ∀ᶠ i in atTop, f i<g i := by
  filter_upwards [hf.eventually_lt hg hFG,hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi hpos
  exact_mod_cast (div_lt_div_iff_of_pos_right hpos).1 hi

/-- All finite actual cores at once, plus the exact normalized limit
of the common finite hole count. -/
theorem actual_dense_core_sequence
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m : ℕ→ℕ) {A M : ℝ}
    (rank : CentralEarlyRankOne S scale F a m A)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M)) :
    Tendsto (fun i => (actualDenseHoles S scale a m i:ℝ)/scale i)
      atTop (𝓝 (earlyHoles A M (F (C₀-3*A)))) ∧
    ∀ᶠ i in atTop, ∀ j, 2≤j → ∀ z, coreStart (a i) (actualDenseHoles S scale a m i) j≤z →
      z+2*actualDenseHoles S scale a m i≤j*m i → z∈S i := by
  classical
  refine ⟨?_,?_⟩
  · exact true_holes_limit a m p.scaleTop
      (rank.finite.mono (fun _ H => H.1))
      (rank.finite.mono (fun _ H => H.2.2.2.1.le)) ha hm rank.mass
  · filter_upwards [rank.finite] with i hi
    obtain ⟨hP,haP,hmP,hab,hcard,hg,hκ⟩ := hi
    intro j hj z hL hR
    exact rank_one_true_core (S i) (centralEarlyWindow S scale a i) hP haP hmP hab
      (fun _ hx => (Finset.mem_filter.mp hx).2) hcard hg
      (by simpa only [JSP000299.levKappa] using hκ) hj hL hR

/-- In the equality neighborhood, the real geometric positioning is
realized eventually by concrete finite windows. Their exact covers and
endpoint anchors are available for the finite mixed-core theorem. -/
theorem actual_dense_covered_anchors
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (loc : Location A M (F (C₀-3*A))) (rank : CentralEarlyRankOne S scale F a m A)
    (haL : C₀/5≤A) (haU : A≤17/18) (hmL : 1≤M)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hnlim : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hA : ∀ᶠ i in atTop, a i∈S i) (hM : ∀ᶠ i in atTop, m i∈S i)
    (hMin : ∀ᶠ i in atTop, ∀ x∈S i, 0<x → a i≤x)
    (hMax : ∀ᶠ i in atTop, ∀ x∈S i, x≤centralEarlyCap scale a i → x≤m i) :
    ∀ᶠ i in atTop,
      let cap := ⌊C₀*scale i⌋₊
      let D := actualDenseHoles S scale a m i
      let T := selectedFourBands (S i) (a i) (m i) (n i) cap D
      JSP000299.closedPrefix (S i) cap⊆insert 0 (T 0∪T 1∪T 2∪T 3) ∧
      (∀ j : Fin 4, (j.val+1)*a i∈T j) ∧
      (∀ j : Fin 4, j≠3 → (j.val+1)*m i∈T j) ∧
      9*m i<n i+2*D ∧ n i<10*a i+2*D := by
  let W := F (C₀-3*A)
  let D := earlyHoles A M W
  let d := actualDenseHoles S scale a m
  obtain ⟨hd,hC⟩ := actual_dense_core_sequence p a m rank ha hm
  have hDP : 0≤D := loc.holes_nonneg
  have hDu := loc.hole_budget
  have hWu := loc.excess_budget.2
  have hDlow : 0<W := by linarith only [hWu]
  have hDsmall : D<16/1000 := by linarith only [hDu,hWu]
  have hDe : D=M-A-W := rfl
  have hCap := JSP000299.tendsto_floor_mul_div scale p.scaleTop C₀ (by norm_num)
  have hE := tendsto_integer_earlyCap a p.scaleTop (by norm_num : (0:ℝ)≤C₀)
    (by linarith only [haU]) ha
  have h4a : Tendsto (fun i => ((4*a i:ℕ):ℝ)/scale i) atTop (𝓝 (4*A)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using ha.const_mul (4:ℝ)
  have h4 := aligned_limit_strict p.scaleTop h4a hCap (by linarith only [haU])
  have hStart (j : ℕ) := true_coreStart_limit ha hd j
  have hEnd (j : ℕ) (hj : 2*D<(j:ℝ)*M) := true_coreEnd_limit p.scaleTop hm hd j hj
  have hL9 := aligned_limit_strict p.scaleTop (hStart 9) hnlim (by norm_num; linarith only [haU,hDsmall])
  have hn₂ : Tendsto (fun i => ((n i+2*d i:ℕ):ℝ)/scale i) atTop (𝓝 (N₀+2*D)) := by
    simpa only [d,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc] using
      hnlim.add (hd.const_mul (2:ℝ))
  have hm₁₀ : Tendsto (fun i => ((10*m i:ℕ):ℝ)/scale i) atTop (𝓝 (10*M)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hm.const_mul (10:ℝ)
  have hR10 := aligned_limit_strict p.scaleTop hn₂ hm₁₀ (by linarith only [hmL,hDsmall])
  have numeric (j : ℕ) (hLj : 6≤j) (hHj : j≤8) :
      2*D<(j:ℝ)*M ∧ (j:ℝ)*A+2*D<(j:ℝ)*M-2*D ∧ (j:ℝ)*M-2*D<N₀ := by
    have hL : (6:ℝ)≤j := by exact_mod_cast hLj
    have hH : (j:ℝ)≤8 := by exact_mod_cast hHj
    have hM0 : 0≤M := by linarith only [hmL]
    have hM6 := mul_le_mul_of_nonneg_right hL hM0
    have hM8 := mul_le_mul_of_nonneg_right hH hM0
    have hAM : 0≤M-A := by linarith only [hDe,hDP,hDlow]
    have hWidth := mul_le_mul_of_nonneg_right hL hAM
    have h8 := loc.gap8_start
    simp only [gapLo,Nat.cast_ofNat] at h8
    refine ⟨by linarith only [hM6,hmL,hDsmall],
      by linarith only [hWidth,hDe,hDP,hDlow],
      by linarith only [hmL,hM8,h8]⟩
  have hMLim := (true_mirror_limits p.scaleTop ha hm hd hnlim 8
    (numeric 8 (by decide) (by decide)).1 (numeric 8 (by decide) (by decide)).2.2
    ((numeric 8 (by decide) (by decide)).2.1.trans (numeric 8 (by decide) (by decide)).2.2)).1
  have hE8 := aligned_limit_strict p.scaleTop hMLim hE (by
    have h := loc.gap8_below_early_cut
    simp only [gapLo,Nat.cast_ofNat] at h
    linarith only [h])
  have hfinite : ∀ᶠ i in atTop, ∀ j ∈ Finset.Icc 6 8,
      coreEnd (m i) (d i) j<n i ∧ coreStart (a i) (d i) j<coreEnd (m i) (d i) j := by
    apply (Filter.eventually_all_finset (Finset.Icc 6 8)).mpr
    intro j hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hDpos,hWidth,hEndN⟩ := numeric j hlo hhi
    exact (aligned_limit_strict p.scaleTop (hEnd j hDpos) hnlim hEndN).and
      (aligned_limit_strict p.scaleTop (hStart j) (hEnd j hDpos) hWidth)
  filter_upwards [hC,h4,hL9,hR10,hE8,hfinite,hn,hA,hM,hMin,hMax,rank.finite]
    with i hCi h4i hL9i hR10i hE8i hfi hni hai hmi hMini hMaxi hRanki
  let cap := ⌊C₀*scale i⌋₊
  obtain ⟨_,_,_,hAim,_,_,_⟩ := hRanki
  obtain ⟨h9,h10⟩ := oriented_nine_ten_from_cores (S i) (a:=a i) (m:=m i) (D:=d i) hni
    (fun z hl hr => hCi 9 (by decide) z hl hr)
    (fun z hl hr => hCi 10 (by decide) z hl hr) hL9i.le hR10i.le
  have hBounds (j : ℕ) (hL : 6≤j) (hH : j≤8) :=
    hfi j (Finset.mem_Icc.mpr ⟨hL,hH⟩)
  have hC' (j : ℕ) (hL : 6≤j) (hH : j≤8) (z : ℕ)
      (hl : coreStart (a i) (d i) j≤z) (hr : z≤coreEnd (m i) (d i) j) : z∈S i := by
    have H := (hBounds j hL hH).2
    have hh : z+2*d i≤j*m i := by dsimp only [coreStart,coreEnd] at hl hr H; omega
    exact hCi j (by omega) z hl hh
  have hCover := selectedFourBands_cover (S i) (a i) (m i) (n i) cap
    (centralEarlyCap scale a i) (d i) hni hMini hMaxi hE8i.le
    (fun j hL hH => (hBounds j hL hH).1.le)
    (fun j hL hH => (hBounds j hL hH).2.le) hC'
  have hHoleSmall : 2*d i≤6*m i := by
    have H := (hBounds 6 (by decide) (by decide)).2
    dsimp only [coreStart,coreEnd] at H
    omega
  have hAnchor := selectedFourBands_anchors (S i) hai hmi hAim.le
    h9.le h10.le h4i.le hHoleSmall
  exact ⟨hCover,hAnchor.1,hAnchor.2,h9,h10⟩

end JSP000299.Certificates.CentralDense
