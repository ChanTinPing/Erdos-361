import JSP000299.PrefixProfile
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.Encodable

open Filter Topology

namespace JSP000299

private theorem scaled_rounded_nonneg_le (S : ℕ → AddSubmonoid ℕ) (scale : ℕ → ℝ)
    (i : ℕ) (t : ℝ) (hi : 0 < scale i) :
    0 ≤ scaledRoundedPrefix S scale i t ∧
      scaledRoundedPrefix S scale i t ≤ max 0 t + 1/scale i := by
  classical
  let U := ⌊max 0 t * scale i⌋₊
  have hU := Nat.floor_le (mul_nonneg (le_max_left (0:ℝ) t) hi.le)
  have hc : (closedPrefix (S i) U).card ≤ U+1 := by
    have h := Finset.card_le_card (show closedPrefix (S i) U ⊆ Finset.Icc 0 U
      from Finset.filter_subset _ _)
    simpa only [Nat.card_Icc, Nat.sub_zero] using h
  have hc' : ((closedPrefix (S i) U).card : ℝ) ≤ (U : ℝ)+1 := by exact_mod_cast hc
  constructor
  · change 0 ≤ ((closedPrefix (S i) U).card : ℝ)/scale i
    positivity
  · change ((closedPrefix (S i) U).card : ℝ)/scale i ≤ max 0 t + 1/scale i
    apply (div_le_iff₀ hi).2
    rw [add_mul, div_mul_cancel₀ 1 hi.ne']
    exact hc'.trans (add_le_add hU le_rfl)

private theorem scaled_rounded_dist_le (S : ℕ → AddSubmonoid ℕ) (scale : ℕ → ℝ)
    (i : ℕ) (t u : ℝ) (hi : 0 < scale i) :
    dist (scaledRoundedPrefix S scale i t) (scaledRoundedPrefix S scale i u) ≤
      dist t u + 1/scale i := by
  wlog htu : u ≤ t generalizing t u
  · rw [dist_comm (scaledRoundedPrefix S scale i t), dist_comm t]
    exact this u t (by linarith)
  let T := ⌊max 0 t * scale i⌋₊
  let U := ⌊max 0 u * scale i⌋₊
  have hmax : max 0 u ≤ max 0 t := max_le_max_left 0 htu
  have hUT : U ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_right hmax hi.le)
  have hT : (T : ℝ) ≤ max 0 t * scale i := Nat.floor_le (mul_nonneg (le_max_left _ _) hi.le)
  have hU : max 0 u * scale i < (U : ℝ)+1 := Nat.lt_floor_add_one _
  have hUT' : (U : ℝ) ≤ (T : ℝ) := by exact_mod_cast hUT
  rw [Real.dist_eq, Real.dist_eq]
  exact (scaled_prefix_abs_difference (S i) T U (scale i) hi).trans (calc
    |(T : ℝ)/scale i-(U : ℝ)/scale i| ≤ |max 0 t-max 0 u| + 1/scale i := by
      rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hUT') hi.le),
        abs_of_nonneg (sub_nonneg.mpr hmax)]
      apply (div_le_iff₀ hi).2
      rw [add_mul, sub_mul, div_mul_cancel₀ 1 hi.ne']
      linarith
    _ ≤ |t-u|+1/scale i := add_le_add (abs_max0_sub_le t u) le_rfl)

 /-- Integer semigroup prefixes always have a subsequence with a genuine
 moving-threshold profile. The extraction is the compact countable product
 of rational-coordinate value intervals, followed by a Lipschitz extension. -/
theorem exists_realizedPrefixLimit_subsequence (S : ℕ → AddSubmonoid ℕ) (scale : ℕ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ F : ℝ → ℝ, RealizedPrefixLimit (S ∘ φ) (scale ∘ φ) F := by
  classical
  let X : ℕ → ℚ → ℝ := fun i q => scaledRoundedPrefix S scale i q
  let K : Set (ℚ → ℝ) := Set.univ.pi (fun q : ℚ => Set.Icc 0 (max 0 (q : ℝ) + 1))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hXin : ∀ᶠ i in atTop, X i ∈ K := by
    filter_upwards [hscale.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
    change ∀ q ∈ (Set.univ : Set ℚ), X i q ∈ Set.Icc 0 (max 0 (q : ℝ)+1)
    intro q _
    have hi0 : 0 < scale i := by linarith
    have hc := scaled_rounded_nonneg_le S scale i q hi0
    have hunit : 1/scale i ≤ 1 := (div_le_iff₀ hi0).2 (by simpa only [one_mul] using hi)
    exact ⟨hc.1, hc.2.trans (add_le_add le_rfl hunit)⟩
  obtain ⟨G, _, φ, hφ, hG⟩ := hK.tendsto_subseq' hXin.frequently
  have hΦ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hscale' := hscale.comp hΦ
  have hpos := hscale'.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun i => 1/scale (φ i)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hscale'
  have hcoord (q : ℚ) : Tendsto (fun i => X (φ i) q) atTop (𝓝 (G q)) := tendsto_pi_nhds.1 hG q
  have hGdist (q r : ℚ) : dist (G q) (G r) ≤ dist (q : ℝ) (r : ℝ) := by
    have hRHS : Tendsto (fun i => dist (q : ℝ) (r : ℝ)+1/scale (φ i)) atTop
        (𝓝 (dist (q : ℝ) (r : ℝ))) := by simpa only [add_zero] using tendsto_const_nhds.add hinv
    exact le_of_tendsto_of_tendsto ((hcoord q).dist (hcoord r)) hRHS
      (hpos.mono (fun i hi => scaled_rounded_dist_le S scale (φ i) q r hi))
  let castQ : ℚ → ℝ := fun q => q
  let J (t : ℝ) : ℝ := if h : t ∈ Set.range castQ then G (Classical.choose h) else 0
  have hJ (q : ℚ) : J (q : ℝ) = G q := by
    have hh : (q : ℝ) ∈ Set.range castQ := Set.mem_range_self q
    rw [show J (q : ℝ) = G (Classical.choose hh) by dsimp only [J]; rw [dif_pos hh]]
    congr 1
    exact Rat.cast_injective (Classical.choose_spec hh)
  have hJLip : LipschitzOnWith 1 J (Set.range castQ) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩
    change dist (J (q:ℝ)) (J (r:ℝ)) ≤ (↑(1 : NNReal) : ℝ) * dist (q:ℝ) (r:ℝ)
    simpa only [hJ, NNReal.coe_one, one_mul] using hGdist q r
  obtain ⟨F, hFLip, hFJ⟩ := hJLip.extend_real
  have hFQ (q : ℚ) : F (q : ℝ) = G q := (hFJ (Set.mem_range_self q)).symm.trans (hJ q)
  have hpoint (t : ℝ) : Tendsto (fun i => scaledRoundedPrefix S scale (φ i) t) atTop (𝓝 (F t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt t (show ε/8 > 0 by positivity)
    have hqF : Tendsto (fun i => scaledRoundedPrefix S scale (φ i) (q:ℝ)) atTop
        (𝓝 (F (q:ℝ))) := by rw [hFQ]; exact hcoord q
    have hqclose := (Metric.tendsto_nhds.mp hqF) (ε/8) (by positivity)
    have hinvClose := hinv.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity))
    have hFdis := hFLip.dist_le_mul (q:ℝ) t
    simp only [NNReal.coe_one, one_mul] at hFdis
    filter_upwards [hpos, hqclose, hinvClose] with i hi hic hiinv
    have hFi := scaled_rounded_dist_le S scale (φ i) t q hi
    have ha := dist_triangle (scaledRoundedPrefix S scale (φ i) t)
      (scaledRoundedPrefix S scale (φ i) (q:ℝ)) (F t)
    have hb := dist_triangle (scaledRoundedPrefix S scale (φ i) (q:ℝ)) (F (q:ℝ)) (F t)
    rw [dist_comm (q:ℝ) t] at hFdis
    linarith
  exact ⟨φ,hφ,F,realizedPrefixLimit_of_pointwise hscale' hpoint⟩

end JSP000299
