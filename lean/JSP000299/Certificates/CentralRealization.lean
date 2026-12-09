import JSP000299.AperyCertificateBridge
import JSP000299.PrefixProfile
import JSP000299.Certificates.CentralBase0Proof

open Filter Topology

namespace JSP000299.Certificates

theorem realized_standard_prefix_bounds
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) :
    Monotone F ∧ (∀ t, 0 ≤ F t) ∧ (∀ s t, s ≤ t → F t - F s ≤ t-s) := by
  let T (i : ℕ) (t : ℝ) : ℕ := ⌊max 0 t * scale i⌋₊
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hT (t : ℝ) := JSP000299.tendsto_floor_mul_div scale p.scaleTop (max 0 t) (le_max_left 0 t)
  have hF (t : ℝ) :
      Tendsto (fun i => ((JSP000299.closedPrefix (S i) (T i t)).card : ℝ)/scale i) atTop (𝓝 (F t)) := by
    have h := p.moving (fun i => T i t) (max 0 t) (hT t)
    by_cases ht : 0 ≤ t
    · simpa only [max_eq_right ht] using h
    · have ht' : t ≤ 0 := by linarith
      rw [max_eq_left ht', p.vanish _ le_rfl] at h
      rwa [p.vanish _ ht']
  have hmono : Monotone F := by
    intro s t hst
    apply le_of_tendsto_of_tendsto (hF s) (hF t)
    filter_upwards [hpos] with i hi
    have hTst : T i s ≤ T i t :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le_max_left 0 hst) hi.le)
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card (JSP000299.closedPrefix_mono (S i) hTst)) hi.le
  refine ⟨hmono, ?_, ?_⟩
  · intro t
    exact ge_of_tendsto (hF t) (hpos.mono (fun i hi =>
      div_nonneg (Nat.cast_nonneg _) hi.le))
  · intro s t hst
    have h := le_of_tendsto_of_tendsto ((hF t).sub (hF s)).abs
        (((hT t).sub (hT s)).abs)
        (hpos.mono (fun i hi => JSP000299.scaled_prefix_abs_difference (S i) (T i t) (T i s) (scale i) hi))
    have h' := h.trans (JSP000299.abs_max0_sub_le t s)
    rwa [abs_of_nonneg (sub_nonneg.mpr (hmono hst)), abs_of_nonneg (sub_nonneg.mpr hst)] at h'

theorem realized_prefix_vanish_to_least
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a : ℕ → ℕ) {A : ℝ}
    (hmin : ∀ᶠ i in atTop, ∀ x : ℕ, x ∈ S i → 0<x → a i≤x)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A)) :
    ∀ t ≤ A, F t=0 := by
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hlt : ∀ t < A, F t = 0 := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · exact p.vanish t ht0
    have ht0' : 0≤t := by linarith
    let T i := ⌊t*scale i⌋₊
    have hT := JSP000299.tendsto_floor_mul_div scale p.scaleTop t ht0'
    have hdiff : Tendsto (fun i => (T i:ℝ)/scale i-(a i:ℝ)/scale i) atTop (𝓝 (t-A)) :=
      hT.sub ha
    have hv := hdiff.eventually (gt_mem_nhds (show t-A<0 by linarith))
    have hzero : Tendsto (fun i : ℕ => 1/scale i) atTop (𝓝 (0:ℝ)) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
    apply tendsto_nhds_unique (p.moving T t hT)
    apply hzero.congr'
    filter_upwards [hmin,hpos,hv] with i hmi hsi hvi
    have hita : T i < a i := by
      have hR : (T i:ℝ)/scale i < (a i:ℝ)/scale i := sub_neg.mp hvi
      exact_mod_cast (div_lt_div_iff_of_pos_right hsi).1 hR
    have hs : JSP000299.closedPrefix (S i) (T i) = {0} := by
      classical
      ext x
      simp only [JSP000299.closedPrefix,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxT,hxS⟩
        by_contra hn
        exact (not_le_of_gt (hxT.trans_lt hita)) (hmi x hxS (Nat.pos_of_ne_zero hn))
      · intro e
        subst x
        exact ⟨Nat.zero_le _, (S i).zero_mem⟩
    simp only [hs,Finset.card_singleton,Nat.cast_one]
  let U : Set ℝ := { t | F t = 0 }
  have hU : IsClosed U := isClosed_singleton.preimage p.continuous
  have hsubset : Set.Iio A ⊆ U := fun t ht => hlt t ht
  have hC := closure_minimal hsubset hU
  rw [closure_Iio] at hC
  exact fun _ ht => hC (Set.mem_Iic.mpr ht)

/-- Analytic geometry still needed after building true translated-modulus
windows from the underlying sequence. No matrix rows are assumed directly. -/
structure CentralGeometry (F : ℝ → ℝ) (C A M W : ℝ) : Prop where
  beforeTop : ∀ s t, M ≤ s → s ≤ t → t ≤ C-3*A → F t=F s
  gapThree : ∀ s t, (C-A)/3 ≤ s → s ≤ t → t ≤ 10/9 → F t=F s
  gapTwo : ∀ s t, (C-A)/2 ≤ s → s ≤ t → t ≤ 8/5 → F t=F s
  early : W ≤ F (C-3*A)

noncomputable def centralBaseline_of_realized
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ → ℕ)
    {N C A M a0 a1 m0 m1 W : ℝ}
    (hC : 0≤C) (hA : 0<A) (hM : 0<M)
    (haBox : a0≤A ∧ A≤a1) (hmBox : m0≤M ∧ M≤m1)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x ∈ S k → 0<x → a k≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (g : CentralGeometry F C A M W) :
    CentralBaseline F N C a0 a1 m0 m1 W := by
  obtain ⟨hmono,hpos,hunit⟩ := realized_standard_prefix_bounds p
  have hcap : ∀ t, t ≤ C → F t ≤ C := by
    intro t ht
    have hh := hunit 0 C hC
    rw [p.vanish 0 le_rfl] at hh
    exact (hmono ht).trans (by linarith)
  exact ⟨A,M,haBox,hmBox,hmono,hpos,hcap,hunit,
    realized_prefix_vanish_to_least p a hmin ha,
    g.beforeTop,g.gapThree,g.gapTwo,g.early,
    JSP000299.certificate_trueAperyModulus_combination p n a m hA hM hn hdeep hamem hmmem hN ha hm⟩

/-- The first central box, now with its actual-modulus hypotheses obtained
from underlying integer semigroups. Only the separate analytic geometry of
its early-prefix cuts remains to be supplied. -/
theorem CentralBase0.of_realized
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ → ℕ) {A M : ℝ}
    (haBox : 65/72≤A ∧ A≤131/144) (hmBox : 37/36≤M ∧ M≤149/144)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x ∈ S k → 0<x → a k≤x)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 (28/3)))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (g : CentralGeometry F (37/9) A M (13/144)) :
    F (37/9) ≤ (1721/1728 : ℚ) := by
  have hA : 0 < A := (by norm_num : (0:ℝ)<65/72).trans_le haBox.1
  have hM : 0 < M := (by norm_num : (0:ℝ)<37/36).trans_le hmBox.1
  exact physical F (centralBaseline_of_realized p n a m (by norm_num) hA hM haBox hmBox
    hn hdeep hamem hmmem hmin hN ha hm g)

end JSP000299.Certificates
