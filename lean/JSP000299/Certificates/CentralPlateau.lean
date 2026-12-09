import JSP000299.Certificates.CentralRealization
import Mathlib.Data.Nat.Cast.Order.Ring

open Filter Topology

namespace JSP000299.Certificates

/-- The exact integer threshold used by the earliest ordinary cap, including
its floor and natural subtraction, has the expected real limit. -/
theorem tendsto_integer_earlyCap {scale : ℕ→ℝ} (a : ℕ→ℕ) {C A : ℝ}
    (hs : Tendsto scale atTop atTop) (hC : 0≤C) (hA : 3*A<C)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A)) :
    Tendsto (fun k => ((⌊C*scale k⌋₊-3*a k : ℕ):ℝ)/scale k)
      atTop (𝓝 (C-3*A)) := by
  let U (k : ℕ) := ⌊C*scale k⌋₊
  have hU := JSP000299.tendsto_floor_mul_div scale hs C hC
  have hA' : Tendsto (fun k => ((3*a k : ℕ):ℝ)/scale k) atTop (𝓝 (3*A)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using ha.const_mul 3
  have hdiff := hU.sub hA'
  apply hdiff.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ)),
    hdiff.eventually (lt_mem_nhds (sub_pos.mpr hA))] with k hpos hk
  have hle : 3*a k≤U k := by
    have hlt := (div_lt_div_iff_of_pos_right hpos).1 (sub_pos.mp hk)
    exact_mod_cast hlt.le
  rw [Nat.cast_sub hle,sub_div]

/-- There is no jump above an actual moving early maximum. The clamped
integer thresholds both lie between that maximum and the moving early cap,
even when a limiting endpoint exactly equals one of them. -/
theorem realized_prefix_plateau_of_earlyMax
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (m E : ℕ→ℕ) {M T : ℝ}
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M))
    (hE : Tendsto (fun k => (E k:ℝ)/scale k) atTop (𝓝 T))
    (hmax : ∀ᶠ k in atTop, m k≤E k ∧ ∀ x : ℕ, x∈S k → x≤E k → x≤m k)
    {s t : ℝ} (hs0 : 0≤s) (hs : M≤s) (hst : s≤t) (ht : t≤T) :
    F t=F s := by
  classical
  let Q (x : ℝ) (k : ℕ) : ℕ := min (E k) (max (m k) ⌊x*scale k⌋₊)
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hlimQ (x : ℝ) (hx0 : 0≤x) (hx1 : M≤x) (hx2 : x≤T) :
      Tendsto (fun k => (Q x k:ℝ)/scale k) atTop (𝓝 x) := by
    have hT := JSP000299.tendsto_floor_mul_div scale p.scaleTop x hx0
    have h := hE.min (hm.max hT)
    rw [max_eq_right hx1,min_eq_right hx2] at h
    apply h.congr'
    filter_upwards [hpos] with k hk
    have hF : Monotone (fun u : ℝ => u/scale k) :=
      fun _ _ hst' => div_le_div_of_nonneg_right hst' hk.le
    simp only [Q,Nat.cast_min,Nat.cast_max]
    exact ((hF.map_min).trans (congrArg (min ((E k:ℝ)/scale k)) hF.map_max)).symm
  have hS := p.moving (Q s) s (hlimQ s hs0 hs (hst.trans ht))
  have hT := p.moving (Q t) t (hlimQ t (hs0.trans hst) (hs.trans hst) ht)
  apply tendsto_nhds_unique hT
  apply hS.congr'
  filter_upwards [hmax,hpos] with k hmk hpk
  have hQmono : Q s k≤Q t k := by
    apply min_le_min_left
    apply max_le_max_left
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hst hpk.le)
  have hQt : Q t k≤E k := min_le_left _ _
  have hQs : m k≤Q s k := le_min hmk.1 (le_max_left _ _)
  have heq : JSP000299.closedPrefix (S k) (Q t k) =
      JSP000299.closedPrefix (S k) (Q s k) := by
    ext x
    simp only [JSP000299.closedPrefix,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and]
    exact ⟨fun hx => ⟨(hmk.2 x hx.2 (hx.1.trans hQt)).trans hQs,hx.2⟩,
      fun hx => ⟨hx.1.trans hQmono,hx.2⟩⟩
  rw [heq]

end JSP000299.Certificates
