import JSP000299.Certificates.CentralReflectionLimit
import JSP000299.Certificates.CentralMultiGrowth
import JSP000299.Certificates.CentralStrongEarly
import JSP000299.Certificates.CentralSparseLevGeometry

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def sparseBoxWidth (a₀ a₁ : ℝ) : ℝ := max (1-a₁) ((3*a₀-2)/13)

noncomputable def sparseGapBound (a₀ a₁ m₁ : ℝ) : ℝ :=
  2*(m₁-a₀-sparseBoxWidth a₀ a₁)

/-- Mathematical rows shared by all seven source sparse boxes. They are
derived below from actual integer semigroups; none is an assumed LP row. -/
structure CentralSparseBox (F : ℝ→ℝ) (a₀ a₁ m₀ m₁ : ℝ) where
  base : CentralBaseline F N₀ C₀ a₀ a₁ m₀ m₁ (sparseBoxWidth a₀ a₁)
  reflect : ∀ (r q : ℕ) {lo hi u v : ℝ}, 0≤lo → lo<hi → 0≤u → u≤v →
    lo+v+((r:ℝ)*a₁+(q:ℝ)*m₁)≤N₀ →
    N₀≤hi+u+((r:ℝ)*a₀+(q:ℝ)*m₀) →
    (F hi-F lo)+(F v-F u)≤hi-lo
  growth : ∀ (k : ℕ) {t u L U : ℝ}, a₁<t → a₁<u → t≤C₀-3*a₁ → u≤C₀-3*a₁ →
    L≤((k:ℝ)+1)*a₀ → t+(k:ℝ)*m₁≤U →
    F t+(k:ℝ)*F u≤F U-F L
  gap : ∀ (j r k₀ k : ℕ), 2≤j → 0<k → ∀ {s t : ℝ}, 0≤s → s≤t →
    (N₀-(r:ℝ)*a₀-((j:ℝ)+(k₀:ℝ))*m₀+sparseGapBound a₀ a₁ m₁)/(k:ℝ)≤s →
    t≤(N₀-((j:ℝ)+(r:ℝ))*a₁-(k₀:ℝ)*m₁-sparseGapBound a₀ a₁ m₁)/(k:ℝ) →
    F t=F s
  small : ∀ s, s≤C₀-3*a₁ → F s≤281/2970

/-- The real data come from genuine semigroup prefix limits on the sole
sparse-side mass split, and both ordinary and extra rows follow uniformly. -/
noncomputable def centralSparseBox_of_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ)
    {A M a₀ a₁ m₀ m₁ : ℝ}
    (hEight : 8/9≤a₀) (hBoundA : a₁≤136/144) (hLowM : 1≤m₀) (hUpM : m₁≤150/144)
    (haBox : a₀≤A ∧ A≤a₁) (hmBox : m₀≤M ∧ M≤m₁)
    (hex : 1<F C₀) (hsmall : F (C₀-3*A)≤281/2970)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d∣n k)
    (hamem : ∀ᶠ k in atTop, a k∈S k) (hmmem : ∀ᶠ k in atTop, m k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k) :
    CentralSparseBox F a₀ a₁ m₀ m₁ := by
  have hA : 0<A := by linarith only [haBox.1,hEight]
  have hM : 0<M := by linarith only [hmBox.1,hLowM]
  have hAM : A<M := by linarith only [haBox.2,hmBox.1,hBoundA,hLowM]
  have hC3 : 3*A<C₀ := by linarith only [haBox.2,hBoundA]
  have hA1 : A≤1 := by linarith only [haBox.2,hBoundA]
  have hA5 : C₀/5≤A := by linarith only [haBox.1,hEight]
  have hA8 : 8/9≤A := hEight.trans haBox.1
  have hmod := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hA hn hdeep hamem hN ha
  have hstrong := realized_strong_early_mass p a hA8 hA1 ha hamem hmod hex
  have geo := centralEarlyGeometry_of_original p n a m hA5 hA1 hM.le
    hex hn hdeep hamem hmin hmax hN ha hm
  have hW : sparseBoxWidth a₀ a₁≤F (C₀-3*A) := by
    apply max_le
    · have h := geo.early
      linarith only [h,haBox.2]
    · linarith only [hstrong,haBox.1]
  have geo' : CentralGeometry F C₀ A M (sparseBoxWidth a₀ a₁) :=
    ⟨geo.beforeTop,geo.gapThree,geo.gapTwo,hW⟩
  have base := centralBaseline_of_realized p n a m (by norm_num) hA hM haBox hmBox
    hn hdeep hamem hmmem hmin hN ha hm geo'
  obtain ⟨rank,_,hD,_,_⟩ := central_sparse_rankOne_from_excess p a m n hA5
    (haBox.2.trans hBoundA) (hLowM.trans hmBox.1) (hmBox.2.trans hUpM)
    hex ha hm hN hn hdeep hamem hmmem hmin hmax
  have hDD : 2*(M-A-F (C₀-3*A))≤sparseGapBound a₀ a₁ m₁ := by
    unfold sparseGapBound
    linarith only [hW,hmBox.2,haBox.1]
  have hmono := (realized_standard_prefix_bounds p).1
  refine ⟨base, ?_, ?_, ?_, ?_⟩
  · intro r q lo hi u v hl hh hu hv hLB hUB
    let w (i : ℕ) := r*a i+q*m i
    have hw : Tendsto (fun i => (w i:ℝ)/scale i) atTop (𝓝 ((r:ℝ)*A+(q:ℝ)*M)) := by
      simpa only [w,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc] using
        (ha.const_mul (r:ℝ)).add (hm.const_mul (q:ℝ))
    have hwS : ∀ᶠ i in atTop, w i∈S i := by
      filter_upwards [hamem,hmmem] with i haS hmS
      change r*a i+q*m i∈S i
      simpa only [Nat.nsmul_eq_mul] using (S i).add_mem
        ((S i).nsmul_mem haS r) ((S i).nsmul_mem hmS q)
    have r0 := mul_le_mul_of_nonneg_left haBox.1 (Nat.cast_nonneg r : 0≤(r:ℝ))
    have r1 := mul_le_mul_of_nonneg_left haBox.2 (Nat.cast_nonneg r : 0≤(r:ℝ))
    have q0 := mul_le_mul_of_nonneg_left hmBox.1 (Nat.cast_nonneg q : 0≤(q:ℝ))
    have q1 := mul_le_mul_of_nonneg_left hmBox.2 (Nat.cast_nonneg q : 0≤(q:ℝ))
    exact realized_anchored_reflection p n w hl hh hu hv (by linarith only [hLB,r1,q1])
      (by linarith only [hUB,r0,q0]) hN hw hwS hn
  · intro k t u L U hta hua ht hu hL hU
    have hg := central_multi_slice_growth p a m k hA hAM hC3
      (haBox.2.trans_lt hta) (haBox.2.trans_lt hua)
      (by linarith only [ht,haBox.2]) (by linarith only [hu,haBox.2])
      ha hm hamem hmin hmax
    have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
    have hL' := hmono (hL.trans (mul_le_mul_of_nonneg_left haBox.1 (by linarith only [hk])))
    have hUM : (k:ℝ)*M≤(k:ℝ)*m₁ := mul_le_mul_of_nonneg_left hmBox.2 hk
    have hU' := hmono (show t+(k:ℝ)*M≤U by linarith only [hUM,hU])
    linarith only [hg,hL',hU']
  · intro j r k₀ k hj hk s t hs hst hl hr
    have hkp : 0≤(k:ℝ) := Nat.cast_nonneg _
    have rA0 := mul_le_mul_of_nonneg_left haBox.1 (Nat.cast_nonneg r : 0≤(r:ℝ))
    have rA1 := mul_le_mul_of_nonneg_left haBox.2
      (add_nonneg (Nat.cast_nonneg r : 0≤(r:ℝ)) (Nat.cast_nonneg j : 0≤(j:ℝ)))
    have mL' := mul_le_mul_of_nonneg_left hmBox.1
      (add_nonneg (Nat.cast_nonneg k₀ : 0≤(k₀:ℝ)) (Nat.cast_nonneg j : 0≤(j:ℝ)))
    have mR' := mul_le_mul_of_nonneg_left hmBox.2 (Nat.cast_nonneg k₀ : 0≤(k₀:ℝ))
    have hl' : (N₀-(r:ℝ)*A-((k₀:ℝ)+(j:ℝ))*M+2*(M-A-F (C₀-3*A)))/(k:ℝ)≤s := by
      apply le_trans _ hl
      apply div_le_div_of_nonneg_right _ hkp
      rw [add_comm (j:ℝ) (k₀:ℝ)]
      linarith only [rA0,mL',hDD]
    have hr' : t≤(N₀-((r:ℝ)+(j:ℝ))*A-(k₀:ℝ)*M-2*(M-A-F (C₀-3*A)))/(k:ℝ) := by
      apply hr.trans
      apply div_le_div_of_nonneg_right _ hkp
      rw [add_comm (j:ℝ) (r:ℝ)]
      linarith only [rA1,mR',hDD]
    exact central_sparse_profile_gap p a m n j r k₀ k hj hk hA.le rank
      ha hm hN hamem hmmem hn hs hst hD hl' hr'
  · intro s hs
    exact (hmono (by linarith only [hs,haBox.2] : s≤C₀-3*A)).trans hsmall

end JSP000299.Certificates
