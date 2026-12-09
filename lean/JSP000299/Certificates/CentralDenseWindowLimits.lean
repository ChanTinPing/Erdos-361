import JSP000299.Certificates.CentralDenseActualFour

open Filter Topology

namespace JSP000299.Certificates.CentralDense

/-- Inclusive integer holes have the same normalized limit as span
minus mass; the extra finite endpoint contributes exactly 1/scale. -/
theorem true_holes_limit
    {P : ℕ→Finset ℕ} {scale : ℕ→ℝ} (a m : ℕ→ℕ)
    {A M w : ℝ} (hs : Tendsto scale atTop atTop)
    (hP : ∀ᶠ k in atTop, P k⊆Finset.Icc (a k) (m k))
    (hOrder : ∀ᶠ k in atTop, a k≤m k)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hMass : Tendsto (fun i => ((P i).card:ℝ)/scale i) atTop (𝓝 w)) :
    Tendsto (fun i => (physicalHoles (P i) (a i) (m i):ℝ)/scale i)
      atTop (𝓝 (M-A-w)) := by
  have hOne : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hh := (((hm.add hOne).sub ha).sub hMass)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [hP,hOrder] with i hi hj
  have he := physicalHoles_add_card hi
  have hz : physicalHoles (P i) (a i) (m i)+(P i).card+a i=m i+1 := by omega
  have hr : (physicalHoles (P i) (a i) (m i):ℝ)+((P i).card:ℝ)+(a i:ℝ)=(m i:ℝ)+1 := by
    exact_mod_cast hz
  have hx : (physicalHoles (P i) (a i) (m i):ℝ)=(m i:ℝ)+1-(a i:ℝ)-((P i).card:ℝ) := by
    linarith only [hr]
  rw [hx,sub_div,sub_div,add_div]

/-- Subtraction on the actual nonnegative integers agrees with real
subtraction eventually when the normalized difference is strict. -/
theorem normalized_nat_sub_of_strict
    {scale : ℕ→ℝ} {f g : ℕ→ℕ} {F G : ℝ}
    (hs : Tendsto scale atTop atTop) (hFG : G<F)
    (hf : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F))
    (hg : Tendsto (fun i => (g i:ℝ)/scale i) atTop (𝓝 G)) :
    Tendsto (fun i => ((f i-g i:ℕ):ℝ)/scale i) atTop (𝓝 (F-G)) := by
  apply (hf.sub hg).congr'
  filter_upwards [hg.eventually_lt hf hFG,hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi hpos
  have hle : g i≤f i := by exact_mod_cast ((div_lt_div_iff_of_pos_right hpos).1 hi).le
  rw [Nat.cast_sub hle,sub_div]

theorem true_coreStart_limit
    {scale : ℕ→ℝ} {a d : ℕ→ℕ} {A D : ℝ}
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D)) (j : ℕ) :
    Tendsto (fun i => (coreStart (a i) (d i) j:ℝ)/scale i) atTop (𝓝 ((j:ℝ)*A+2*D)) := by
  simpa only [coreStart,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc] using
    (ha.const_mul (j:ℝ)).add (hd.const_mul (2:ℝ))

theorem true_coreEnd_limit
    {scale : ℕ→ℝ} {m d : ℕ→ℕ} {M D : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D))
    (j : ℕ) (hD : 2*D<(j:ℝ)*M) :
    Tendsto (fun i => (coreEnd (m i) (d i) j:ℝ)/scale i) atTop (𝓝 ((j:ℝ)*M-2*D)) := by
  have ht : Tendsto (fun i => ((j*m i:ℕ):ℝ)/scale i) atTop (𝓝 ((j:ℝ)*M)) := by
    simpa only [Nat.cast_mul,mul_div_assoc] using hm.const_mul (j:ℝ)
  have hu : Tendsto (fun i => ((2*d i:ℕ):ℝ)/scale i) atTop (𝓝 (2*D)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hd.const_mul (2:ℝ)
  exact normalized_nat_sub_of_strict hs hD ht hu

theorem true_mirror_limits
    {scale : ℕ→ℝ} {a m d n : ℕ→ℕ} {A M D N : ℝ}
    (hs : Tendsto scale atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 D))
    (hn : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (j : ℕ) (hD : 2*D<(j:ℝ)*M) (hl : (j:ℝ)*M-2*D<N) (hr : (j:ℝ)*A+2*D<N) :
    Tendsto (fun i => (mirrorStart (n i) (m i) (d i) j:ℝ)/scale i)
      atTop (𝓝 (N-((j:ℝ)*M-2*D))) ∧
    Tendsto (fun i => (mirrorEnd (n i) (a i) (d i) j:ℝ)/scale i)
      atTop (𝓝 (N-((j:ℝ)*A+2*D))) :=
  ⟨normalized_nat_sub_of_strict hs hl hn (true_coreEnd_limit hs hm hd j hD),
    normalized_nat_sub_of_strict hs hr hn (true_coreStart_limit ha hd j)⟩


/-- Full clipped subtraction also allows equality in the limiting
endpoints. The real limit is the positive part of the difference. -/
theorem normalized_truncated_sub
    {scale : ℕ→ℝ} {f g : ℕ→ℕ} {F G : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hf : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F))
    (hg : Tendsto (fun i => (g i:ℝ)/scale i) atTop (𝓝 G)) :
    Tendsto (fun i => ((f i-g i:ℕ):ℝ)/scale i) atTop (𝓝 (max 0 (F-G))) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).max (hf.sub hg)
  apply h.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  change max 0 ((f i:ℝ)/scale i-(g i:ℝ)/scale i)=((f i-g i:ℕ):ℝ)/scale i
  by_cases hfg : g i≤f i
  · have hr : (g i:ℝ)≤(f i:ℝ) := by exact_mod_cast hfg
    rw [max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right hr hi.le)),Nat.cast_sub hfg,sub_div]
  · have hgf : f i≤g i := by omega
    have hr : (f i:ℝ)≤(g i:ℝ) := by exact_mod_cast hgf
    rw [max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right hr hi.le)),
      Nat.sub_eq_zero_of_le hgf,Nat.cast_zero,zero_div]

end JSP000299.Certificates.CentralDense
