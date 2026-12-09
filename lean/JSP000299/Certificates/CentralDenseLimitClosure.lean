import JSP000299.Certificates.CentralDenseClose

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- Actual finite window data needed by the final dense upper bound.
The statistics are on physical sets and their actual min/max. No
iterated sumset or center inequality is a field of the packet. -/
structure DenseFinitePacket (S : AddSubmonoid ℕ) (n cap : ℕ) (scale : ℝ) where
  sets : Fin 4→Finset ℕ
  a : Fin 4→ℕ
  b : Fin 4→ℕ
  g : ℕ
  scale_pos : 0<scale
  small_inv : 1/scale≤1/1000
  in_span : ∀ j, sets j⊆Finset.Icc (a j) (b j)
  span_order : ∀ j, a j≤b j
  max_mem : ∀ j, b j∈sets j
  selected : ∀ j z, z∈sets j → z∈S
  small_gaps : ∀ j, BackwardGap (sets j) (a j) (b j) g
  gap_slack : (g:ℝ)/scale<92/1000
  mass_min : ∀ j, 93/1000<((sets j).card:ℝ)/scale
  mass_other : ∀ j, j≠0 → 149/1000<((sets j).card:ℝ)/scale
  cover : JSP000299.closedPrefix S cap⊆insert 0 (sets 0∪sets 1∪sets 2∪sets 3)
  cap_bound : b 3≤cap
  target_missing : n∉S
  left_mix_one : ((a 0+a 1+2*a 2:ℕ):ℝ)/scale+108/1000≤(n:ℝ)/scale
  left_mix_two : ((2*a 0+2*a 1+a 2:ℕ):ℝ)/scale+108/1000≤(n:ℝ)/scale
  right_mix_three : (n:ℝ)/scale+108/1000≤((b 0+b 1+b 2+b 3:ℕ):ℝ)/scale
  early_holes : (physicalHoles (sets 0) (a 0) (b 0):ℝ)/scale<16/1000
  total_holes : let D (j : Fin 4) := physicalHoles (sets j) (a j) (b j)
      ((D 0:ℝ)+(D 1:ℝ)+(D 2:ℝ)+(D 3:ℝ))/scale<184/1000

theorem DenseFinitePacket.bound {S : AddSubmonoid ℕ} {n cap : ℕ} {scale : ℝ}
    (d : DenseFinitePacket S n cap scale) :
    ((JSP000299.closedPrefix S cap).card:ℝ)≤(cap:ℝ)-(n:ℝ)/3+5 :=
  finite_dense_bound_from_true_statistics S d.sets d.a d.b n cap d.g d.scale_pos d.small_inv
    d.in_span d.span_order d.max_mem d.selected d.small_gaps d.gap_slack d.mass_min d.mass_other
    d.cover d.cap_bound d.target_missing d.left_mix_one d.left_mix_two d.right_mix_three
    d.early_holes d.total_holes

/-- The rigorous transfer from the finite dense inequality to the
normalized upper bound. The four endpoints and zero cost (5/scale),
not a nonvanishing error in the target (C-N/3=1). -/
theorem cap_upper_of_eventual_dense_bound
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n : ℕ→ℕ)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hBound : ∀ᶠ i in atTop,
      ((JSP000299.closedPrefix (S i) ⌊C₀*scale i⌋₊).card:ℝ)≤
        (⌊C₀*scale i⌋₊:ℝ)-(n i:ℝ)/3+5) :
    F C₀≤1 := by
  let U (i : ℕ) := ⌊C₀*scale i⌋₊
  have hU := JSP000299.tendsto_floor_mul_div scale p.scaleTop C₀ (by norm_num)
  have hCF := p.moving U C₀ hU
  have hInv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have h5 : Tendsto (fun i => 5/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_one_div,mul_zero] using hInv.const_mul (5:ℝ)
  have hR := (hU.sub (hN.div_const 3)).add h5
  norm_num at hR
  apply le_of_tendsto_of_tendsto hCF hR
  filter_upwards [hBound,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hs
  calc
    _ ≤ ((U i:ℝ)-(n i:ℝ)/3+5)/scale i := div_le_div_of_nonneg_right hi hs.le
    _ = (U i:ℝ)/scale i-((n i:ℝ)/scale i)/3+5/scale i := by rw [add_div,sub_div]; ring

theorem cap_upper_of_eventual_dense_packet
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n : ℕ→ℕ)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hData : ∀ᶠ i in atTop, Nonempty
      (DenseFinitePacket (S i) (n i) ⌊C₀*scale i⌋₊ (scale i))) :
    F C₀≤1 :=
  cap_upper_of_eventual_dense_bound p n hN (hData.mono (fun _ ⟨d⟩ => d.bound))

end JSP000299.Certificates.CentralDense
