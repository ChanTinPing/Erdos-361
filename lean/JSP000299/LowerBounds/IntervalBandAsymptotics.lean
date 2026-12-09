import JSP000299.LowerBounds.IntervalBands
import JSP000299.AperyLimit

open Filter Topology BigOperators
namespace JSP000299

noncomputable def clippedBandEnvelope (k j : ℕ) (c : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, max 0 (min c ((i:ℝ)/(k:ℝ))-(i:ℝ)/((k:ℝ)+1))

private theorem tendsto_openBandIntegerBounds (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n/(k+1)+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1/((k:ℝ)+1))) ∧
    Tendsto (fun n : ℕ => (((n-1)/k:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
  have hnatTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hnatTop
  have pos := eventually_gt_atTop (0:ℕ)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · have hT : Tendsto (fun n : ℕ => 1/((k:ℝ)+1)+1/(n:ℝ)) atTop (𝓝 (1/((k:ℝ)+1))) := by
      simpa only [add_zero] using (tendsto_const_nhds (x:=1/((k:ℝ)+1))).add hinv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · filter_upwards [pos] with n hn
      have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
      apply (le_div_iff₀ hnR).2
      have H := Nat.mod_add_div n (k+1)
      have HR := Nat.mod_lt n (by omega : 0 < k+1)
      have HH : n ≤ (k+1)*(n/(k+1))+ (k+1) := by omega
      have Hreal : (n:ℝ)≤((k:ℝ)+1)*((n/(k+1):ℕ):ℝ)+((k:ℝ)+1) := by exact_mod_cast HH
      rw [show 1/((k:ℝ)+1)*(n:ℝ)=(n:ℝ)/((k:ℝ)+1) by ring]
      apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).2
      push_cast
      nlinarith only [Hreal]
    · filter_upwards [pos] with n hn
      have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
      have HH := Nat.div_mul_le_self n (k+1)
      have Hreal : ((n/(k+1):ℕ):ℝ)*((k:ℝ)+1)≤(n:ℝ) := by exact_mod_cast HH
      have HL := (le_div_iff₀ (show 0<(k:ℝ)+1 by positivity)).2 Hreal
      apply (div_le_iff₀ hnR).2
      rw [add_mul,div_mul_cancel₀ 1 hnR.ne']
      push_cast
      linarith only [HL,show 1/((k:ℝ)+1)*(n:ℝ)=(n:ℝ)/((k:ℝ)+1) by ring]
  · have hT : Tendsto (fun n : ℕ => 1/(k:ℝ)-1/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=1/(k:ℝ))).sub hinv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds
    · filter_upwards [pos] with n hn
      have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
      have H := Nat.mod_add_div (n-1) k
      have HM := Nat.mod_lt (n-1) hk
      have HH : n ≤ k*((n-1)/k)+k := by omega
      have Hreal : (n:ℝ) ≤ (k:ℝ)*(((n-1)/k:ℕ):ℝ)+(k:ℝ) := by exact_mod_cast HH
      have Hlow : (n:ℝ)/(k:ℝ) ≤ (((n-1)/k:ℕ):ℝ)+1 := by
        apply (div_le_iff₀ hkR).2
        nlinarith only [Hreal]
      apply (le_div_iff₀ hnR).2
      rw [sub_mul,div_mul_cancel₀ 1 hnR.ne']
      linarith only [Hlow,show 1/(k:ℝ)*(n:ℝ)=(n:ℝ)/(k:ℝ) by ring]
    · filter_upwards [pos] with n hn
      have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
      have hh := (Nat.div_mul_le_self (n-1) k).trans (Nat.sub_le n 1)
      have Hreal : (((n-1)/k:ℕ):ℝ)*(k:ℝ)≤(n:ℝ) := by exact_mod_cast hh
      apply (div_le_iff₀ hnR).2
      rw [show 1/(k:ℝ)*(n:ℝ)=(n:ℝ)/(k:ℝ) by ring]
      exact (le_div_iff₀ hkR).2 Hreal

/-- A fixed finite sum of clipping profiles of strict generator bands
gives the original asymptotic lower bound, uniformly over all targets. -/
theorem eventually_density_lower_by_open_bands (k j : ℕ) (hk : 0<k) (hj : j≤k)
    (c : ℝ) (hc : 0≤c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, clippedBandEnvelope k j c-ε≤density c n := by
  let E (n : ℕ) := ⌊c*(n:ℝ)⌋₊
  let L (n : ℕ) := n/(k+1)+1
  let U (n : ℕ) := (n-1)/k
  let count (i n : ℕ) := min (E n) (i*U n)+1-i*L n
  let frac (i : ℕ) : ℝ := max 0 (min c ((i:ℝ)/(k:ℝ))-(i:ℝ)/((k:ℝ)+1))
  have htop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPos := eventually_gt_atTop (0:ℕ)
  have hL : Tendsto (fun n => (L n:ℝ)/(n:ℝ)) atTop (𝓝 (1/((k:ℝ)+1))) :=
    (tendsto_openBandIntegerBounds k hk).1
  have hU : Tendsto (fun n => (U n:ℝ)/(n:ℝ)) atTop (𝓝 (1/(k:ℝ))) :=
    (tendsto_openBandIntegerBounds k hk).2
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hlt : 1/((k:ℝ)+1)<1/(k:ℝ) := one_div_lt_one_div_of_lt hkR (by linarith)
  have hGen : ∀ᶠ n in atTop, L n≤U n := by
    filter_upwards [hPos,hL.eventually_lt hU hlt] with n hn hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by exact_mod_cast hn)).mp hi).le
  have hE : Tendsto (fun n => (E n:ℝ)/(n:ℝ)) atTop (𝓝 c) := tendsto_floor_mul_div _ htop c hc
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp htop
  have hpoint (i : ℕ) : Tendsto (fun n => (count i n:ℝ)/(n:ℝ)) atTop (𝓝 (frac i)) := by
    have H := (tendsto_const_nhds (x:=(0:ℝ))).max
      (((hE.min (hU.const_mul (i:ℝ))).add hi).sub (hL.const_mul (i:ℝ)))
    rw [add_zero,show (i:ℝ)*(1/(k:ℝ))=(i:ℝ)/(k:ℝ) by ring,
        show (i:ℝ)*(1/((k:ℝ)+1))=(i:ℝ)/((k:ℝ)+1) by ring] at H
    apply H.congr'
    filter_upwards [hPos] with n hn
    have hnr : 0<(n:ℝ) := by exact_mod_cast hn
    let X := min (E n) (i*U n)+1
    let Y := i*L n
    have hdiv : min ((E n:ℝ)/(n:ℝ)) ((i:ℝ)*((U n:ℝ)/(n:ℝ))) =
        (min ((E n:ℝ)) ((i:ℝ)*(U n:ℝ)))/(n:ℝ) := by
      rw [←mul_div_assoc]
      rcases le_total (E n:ℝ) ((i:ℝ)*(U n:ℝ)) with hx|hx
      · rw [min_eq_left hx,min_eq_left (div_le_div_of_nonneg_right hx hnr.le)]
      · rw [min_eq_right hx,min_eq_right (div_le_div_of_nonneg_right hx hnr.le)]
    have hExpr : (X:ℝ)/(n:ℝ)-(Y:ℝ)/(n:ℝ) =
        min ((E n:ℝ)/(n:ℝ)) ((i:ℝ)*((U n:ℝ)/(n:ℝ)))+1/(n:ℝ)-(i:ℝ)*((L n:ℝ)/(n:ℝ)) := by
      rw [hdiv]
      dsimp only [X,Y]
      push_cast
      rw [add_div,mul_div_assoc]
    change max 0 (min ((E n:ℝ)/(n:ℝ)) ((i:ℝ)*((U n:ℝ)/(n:ℝ)))+1/(n:ℝ)-(i:ℝ)*((L n:ℝ)/(n:ℝ))) =
      ((X-Y:ℕ):ℝ)/(n:ℝ)
    rw [←hExpr,←sub_div]
    by_cases h : Y≤X
    · rw [Nat.cast_sub h,max_eq_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) hnr.le)]
    · have he : X-Y=0 := by omega
      rw [he,Nat.cast_zero,zero_div,max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast (show X≤Y by omega))) hnr.le)]
  have Hsum := tendsto_finset_sum (Finset.Icc 1 j) (fun i _ => hpoint i)
  have Hlarge := Hsum.eventually (lt_mem_nhds (show clippedBandEnvelope k j c-ε <
    (∑ i ∈ Finset.Icc 1 j, frac i) by change _<clippedBandEnvelope k j c; linarith))
  filter_upwards [hPos,hGen,Hlarge] with n hn hg hl
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have HH := extremum_ge_sum_interval_bands (j:=j) (E:=E n) hn hk hj hg
  have HR : ((∑ i ∈ Finset.Icc 1 j, count i n:ℕ):ℝ)≤(extremum (E n) n:ℝ) := by exact_mod_cast HH
  have HD := div_le_div_of_nonneg_right HR hnr.le
  rw [Nat.cast_sum,Finset.sum_div] at HD
  exact hl.le.trans HD

end JSP000299
