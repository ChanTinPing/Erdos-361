import JSP000299.Certificates.CentralDensePacket
import JSP000299.Certificates.CentralDenseActualSequence
import JSP000299.Certificates.CentralDenseWindowBudget
import JSP000299.Certificates.CentralDenseNumerics

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def nominalLo (A D : ℝ) : Fin 4→ℝ :=
  ![A,gapHi 8 A D,gapHi 7 A D,gapHi 6 A D]
noncomputable def nominalHi (M D : ℝ) : Fin 4→ℝ :=
  ![M,gapLo 7 M D,gapLo 6 M D,C₀]

/-- For these three reflection windows only, the matching early fold
endpoints are strictly inside the integer target on normalization. -/
theorem true_mirror_ranges {A M w D : ℝ} (loc : Location A M w)
    (he : D=earlyHoles A M w) (hm : 1≤M)
    (j : ℕ) (hj₀ : 6≤j) (hj₁ : j≤8) :
    2*D<(j:ℝ)*M ∧ (j:ℝ)*A+2*D<(j:ℝ)*M-2*D ∧ (j:ℝ)*M-2*D<N₀ := by
  have hD : 0≤D := by simpa only [he] using loc.holes_nonneg
  have hδ := loc.hole_budget
  rw [←he] at hδ
  have hw := loc.excess_budget.2
  have hA : D=M-A-w := he
  have hwl : 0<w := by linarith only [hw]
  have hl : (6:ℝ)≤j := by exact_mod_cast hj₀
  have hr : (j:ℝ)≤8 := by exact_mod_cast hj₁
  have hm0 : 0≤M := by linarith only [hm]
  have hc := mul_le_mul_of_nonneg_right hl hm0
  have hC := mul_le_mul_of_nonneg_right hr hm0
  have hΔ : 0≤M-A := by linarith only [hD,hA,hwl]
  have hb := mul_le_mul_of_nonneg_right hl hΔ
  have hI := loc.gap8_start
  rw [←he] at hI
  simp only [gapLo,Nat.cast_ofNat] at hI
  refine ⟨by linarith only [hc,hm,hδ,hw], by linarith only [hb,hD,hA,hwl], ?_⟩
  linarith only [hC,hI,hm]

/-- All nominal bands are the limits of actual integer reflection windows
and the actual cut. These are endpoint limits only, not a claim that all
endpoints are selected. -/
theorem four_nominal_window_limits
    {scale : ℕ→ℝ} {a m n cap d : ℕ→ℕ} {A M w D : ℝ}
    (loc : Location A M w) (he : D=earlyHoles A M w) (hmL : 1≤M)
    (hs : Tendsto scale atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hn : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hc : Tendsto (fun i => (cap i:ℝ)/scale i) atTop (𝓝 C₀))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D)) :
    ∀ j : Fin 4,
      Tendsto (fun i => (fourLo (a i) (n i) (d i) j:ℝ)/scale i) atTop (𝓝 (nominalLo A D j)) ∧
      Tendsto (fun i => (fourHi (m i) (n i) (cap i) (d i) j:ℝ)/scale i)
        atTop (𝓝 (nominalHi M D j)) := by
  have hMir (j : ℕ) (hL : 6≤j) (hH : j≤8) :
      Tendsto (fun i => (mirrorStart (n i) (m i) (d i) j:ℝ)/scale i) atTop (𝓝 (gapLo j M D)) ∧
      Tendsto (fun i => (mirrorEnd (n i) (a i) (d i) j:ℝ)/scale i) atTop (𝓝 (gapHi j A D)) := by
    obtain ⟨hD,hOrd,hN⟩ := true_mirror_ranges loc he hmL j hL hH
    obtain ⟨hl,hr⟩ := true_mirror_limits hs ha hm hd hn j hD hN (hOrd.trans hN)
    constructor
    · convert hl using 2 <;> unfold gapLo <;> ring
    · convert hr using 2 <;> unfold gapHi <;> ring
  intro j
  fin_cases j
  · exact ⟨ha,hm⟩
  · exact ⟨(hMir 8 (by decide) (by decide)).2,(hMir 7 (by decide) (by decide)).1⟩
  · exact ⟨(hMir 7 (by decide) (by decide)).2,(hMir 6 (by decide) (by decide)).1⟩
  · exact ⟨(hMir 6 (by decide) (by decide)).2,hc⟩

theorem four_width_limit
    {scale : ℕ→ℝ} {a m n cap d : ℕ→ℕ} {A M D : ℝ}
    (h : ∀ j : Fin 4,
      Tendsto (fun i => (fourLo (a i) (n i) (d i) j:ℝ)/scale i) atTop (𝓝 (nominalLo A D j)) ∧
      Tendsto (fun i => (fourHi (m i) (n i) (cap i) (d i) j:ℝ)/scale i)
        atTop (𝓝 (nominalHi M D j))) :
    Tendsto (fun i => fourOuterWidth (a i) (m i) (n i) (cap i) (d i)/scale i)
      atTop (𝓝 (outerTotalWidth A M D)) := by
  have h₀ := (h 0).2.sub (h 0).1
  have h₁ := (h 1).2.sub (h 1).1
  have h₂ := (h 2).2.sub (h 2).1
  have h₃ := (h 3).2.sub (h 3).1
  have hh := ((h₀.add h₁).add h₂).add h₃
  change Tendsto _ atTop (𝓝 (outerTotalWidth A M D)) at hh
  simpa only [fourOuterWidth,sub_div,add_div] using hh

theorem normalized_nat_min
    {scale : ℕ→ℝ} {f g : ℕ→ℕ} {F G : ℝ} (hs : Tendsto scale atTop atTop)
    (hf : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F))
    (hg : Tendsto (fun i => (g i:ℝ)/scale i) atTop (𝓝 G)) :
    Tendsto (fun i => ((min (f i) (g i):ℕ):ℝ)/scale i) atTop (𝓝 (min F G)) := by
  apply (hf.min hg).congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  have hmono : Monotone (fun x : ℝ => x/scale i) :=
    fun _ _ h => div_le_div_of_nonneg_right h hi.le
  change min ((f i:ℝ)/scale i) ((g i:ℝ)/scale i)=((min (f i) (g i):ℕ):ℝ)/scale i
  rcases le_total (f i) (g i) with h|h
  · have h' : (f i:ℝ)≤(g i:ℝ) := by exact_mod_cast h
    rw [min_eq_left (hmono h'),min_eq_left h]
  · have h' : (g i:ℝ)≤(f i:ℝ) := by exact_mod_cast h
    rw [min_eq_right (hmono h'),min_eq_right h]

/-- The later three actual cores have plenty of normalized width from
their interiors alone. This outputs the actual integer endpoint order
as well, so subsequent cardinal comparisons do not hide any rounding. -/
theorem later_core_width_eventually
    {scale : ℕ→ℝ} {a m n cap d : ℕ→ℕ} {A M w D : ℝ}
    (loc : Location A M w) (he : D=earlyHoles A M w)
    (haU : A≤17/18) (hmL : 1≤M) (hs : Tendsto scale atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hn : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hc : Tendsto (fun i => (cap i:ℝ)/scale i) atTop (𝓝 C₀))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D)) :
    ∀ᶠ i in atTop, ∀ j : Fin 4, j≠0 →
      let l := coreStart (a i) (d i) (j.val+1)
      let r := min (fourHi (m i) (n i) (cap i) (d i) j) (coreEnd (m i) (d i) (j.val+1))
      l<r ∧ 149/1000<((r:ℝ)-(l:ℝ))/scale i := by
  have hLoHi := four_nominal_window_limits loc he hmL hs ha hm hn hc hd
  have hd0 : 0≤D := by simpa only [he] using loc.holes_nonneg
  have hdhi := loc.hole_budget
  rw [←he] at hdhi
  have heps := loc.excess_budget.2
  have hD : D<16/1000 := by linarith only [hdhi,heps]
  have hW : w=14/135-(14/135-w) := by ring
  have slack := core_mass_slack haU heps hdhi hW
  have hDel : D=M-A-w := he
  have h₉ : 9*M-2*D≤N₀ := by
    have hh := loc.gap8_start
    simp only [gapLo,Nat.cast_ofNat] at hh
    rw [←he] at hh
    linarith only [hh]
  apply Filter.eventually_all.mpr
  intro j
  by_cases hj : j=0
  · exact Eventually.of_forall (fun _ h => (h hj).elim)
  have j2 : (2:ℝ)≤(j.val+1:ℕ) := by
    have aj : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    exact_mod_cast (show 2≤j.val+1 by omega)
  have jM : 2*M≤((j.val+1:ℕ):ℝ)*M :=
    mul_le_mul_of_nonneg_right j2 (by linarith only [hmL])
  have hg : 2*D<((j.val+1:ℕ):ℝ)*M := by linarith only [jM,hmL,hD]
  have hR := normalized_nat_min hs (hLoHi j).2 (true_coreEnd_limit hs hm hd (j.val+1) hg)
  have hL := true_coreStart_limit ha hd (j.val+1)
  have hT := hR.sub hL
  have hTarget : 149/1000<
      min (nominalHi M D j) (((j.val+1:ℕ):ℝ)*M-2*D)-(((j.val+1:ℕ):ℝ)*A+2*D) := by
    fin_cases j
    · exact (hj rfl).elim
    · change 149/1000<min (gapLo 7 M D) (2*M-2*D)-(2*A+2*D)
      have hr : 2*M-2*D≤gapLo 7 M D := by
        simp only [gapLo,Nat.cast_ofNat]
        linarith only [h₉,hd0]
      rw [min_eq_right hr]
      linarith only [slack.2.1,hDel]
    · change 149/1000<min (gapLo 6 M D) (3*M-2*D)-(3*A+2*D)
      have hr : 3*M-2*D≤gapLo 6 M D := by
        simp only [gapLo,Nat.cast_ofNat]
        linarith only [h₉,hd0]
      rw [min_eq_right hr]
      linarith only [slack.2.2.1,hDel]
    · change 149/1000<min C₀ (4*M-2*D)-(4*A+2*D)
      have hmin := slack.2.2.2.1
      have hfirst := hmin.trans_le (min_le_left _ _)
      have hsecond := hmin.trans_le (min_le_right _ _)
      apply (lt_sub_iff_add_lt).2
      exact lt_min (by linarith only [hfirst]) (by linarith only [hsecond,hDel])
  filter_upwards [hT.eventually (lt_mem_nhds hTarget),hs.eventually (eventually_gt_atTop (0:ℝ))]
    with i hi hPos hj'
  let l := coreStart (a i) (d i) (j.val+1)
  let r := min (fourHi (m i) (n i) (cap i) (d i) j) (coreEnd (m i) (d i) (j.val+1))
  have H : 149/1000<(r:ℝ)/scale i-(l:ℝ)/scale i := hi
  have hQ : (l:ℝ)/scale i<(r:ℝ)/scale i := by linarith only [H]
  refine ⟨?_,?_⟩
  · change l<r
    exact_mod_cast (div_lt_div_iff_of_pos_right hPos).1 hQ
  · change 149/1000<((r:ℝ)-(l:ℝ))/scale i
    rwa [sub_div]

end JSP000299.Certificates.CentralDense
