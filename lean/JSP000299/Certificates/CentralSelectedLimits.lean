import JSP000299.Certificates.CentralRealization
import Mathlib.Topology.Sequences

open Filter Topology

namespace JSP000299.Certificates

theorem RealizedPrefixLimit_on_subsequence
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) {φ : ℕ→ℕ} (hφ : StrictMono φ) :
    JSP000299.RealizedPrefixLimit (S ∘ φ) (scale ∘ φ) F := by
  have hpoint (t : ℝ) : Tendsto
      (fun i => JSP000299.scaledRoundedPrefix S scale i t) atTop (𝓝 (F t)) := by
    have h := p.moving (fun i => ⌊max 0 t * scale i⌋₊) (max 0 t)
      (JSP000299.tendsto_floor_mul_div scale p.scaleTop (max 0 t) (le_max_left 0 t))
    by_cases h0 : 0≤t
    · simpa only [max_eq_right h0, JSP000299.scaledRoundedPrefix] using h
    · have h0' : t≤0 := by linarith
      rw [max_eq_left h0', p.vanish _ le_rfl] at h
      simpa only [JSP000299.scaledRoundedPrefix, max_eq_left h0', p.vanish _ h0'] using h
  apply JSP000299.realizedPrefixLimit_of_pointwise (p.scaleTop.comp hφ.tendsto_atTop)
  intro t
  exact (hpoint t).comp hφ.tendsto_atTop

/-- Growth of a genuine prefix inside a bounded positive physical interval
provides a true selected limiting modulus in that interval, after passing to a
subsequence. Round the lower endpoint downward and then enforce strict
integer inequality, so neither interval endpoint needs a hidden shave. -/
theorem exists_realized_modulus_of_prefix_growth
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) {s t : ℝ} (hs : 0≤s)
    (hst : s≤t) (hg : F s<F t) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ b : ℕ→ℕ, ∃ B : ℝ,
      B ∈ Set.Icc s t ∧ (∀ᶠ k in atTop, b k ∈ S (φ k)) ∧
      Tendsto (fun k => (b k:ℝ)/scale (φ k)) atTop (𝓝 B) := by
  classical
  let L (k : ℕ) := ⌊s*scale k⌋₊
  let U (k : ℕ) := ⌊t*scale k⌋₊
  have ht := hs.trans hst
  have hL := p.moving L s (JSP000299.tendsto_floor_mul_div scale p.scaleTop s hs)
  have hU := p.moving U t (JSP000299.tendsto_floor_mul_div scale p.scaleTop t ht)
  have hmass := ((hU.sub hL).eventually (lt_mem_nhds (sub_pos.mpr hg)))
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  let good (k b : ℕ) := b ∈ S k ∧ (b:ℝ)/scale k ∈ Set.Icc s t
  have hgood : ∀ᶠ k in atTop, ∃ b, good k b := by
    filter_upwards [hmass,hpos] with k hmk hsk
    have hmk' : ((JSP000299.closedPrefix (S k) (L k)).card : ℝ)/scale k <
        ((JSP000299.closedPrefix (S k) (U k)).card : ℝ)/scale k := sub_pos.mp hmk
    have hcard : (JSP000299.closedPrefix (S k) (L k)).card <
        (JSP000299.closedPrefix (S k) (U k)).card := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hsk).1 hmk'
    obtain ⟨b,hbU,hbL⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨hbU',hbS⟩ := Finset.mem_filter.mp hbU
    have hge : L k < b := by
      by_contra! he
      exact hbL (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,he⟩,hbS⟩)
    have hlo : s*scale k < (b:ℝ) := Nat.lt_of_floor_lt hge
    have hhi : (b:ℝ) ≤ t*scale k :=
      (by exact_mod_cast (Finset.mem_Icc.mp hbU').2 : (b:ℝ) ≤ (U k:ℝ)).trans
        (Nat.floor_le (mul_nonneg ht hsk.le))
    exact ⟨b,hbS,((lt_div_iff₀ hsk).2 hlo).le,(div_le_iff₀ hsk).2 hhi⟩
  let b (k : ℕ) := if h : ∃ v, good k v then Classical.choose h else 0
  have hg' : ∀ᶠ k in atTop, good k (b k) :=
    hgood.mono (by intro k hk; dsimp only [b]; rw [dif_pos hk]; exact Classical.choose_spec hk)
  obtain ⟨B,hB,φ,hφ,hb⟩ := isCompact_Icc.tendsto_subseq'
    (hg'.mono (fun k hk => hk.2)).frequently
  exact ⟨φ,hφ,b ∘ φ,B,hB,hφ.tendsto_atTop.eventually (hg'.mono (fun k hk => hk.1)),hb⟩

/-- Actual prefix growth yields an actual translated-modulus profile at some
value between the two endpoints. All target avoidance and deep divisibility
conditions are inherited on the selected subsequence. -/
theorem exists_trueAperyModulus_of_prefix_growth
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n : ℕ→ℕ) {N s t : ℝ}
    (hs : 0<s) (hst : s≤t) (hg : F s<F t)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop, d ∣ n k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N)) :
    ∃ B ∈ Set.Icc s t, TrueAperyModulus F N B := by
  obtain ⟨φ,hφ,b,B,hB,hbm,hBlim⟩ := exists_realized_modulus_of_prefix_growth p hs.le hst hg
  have H := hφ.tendsto_atTop
  exact ⟨B,hB,JSP000299.certificate_trueAperyModulus_of_prefixLimit
    (RealizedPrefixLimit_on_subsequence p hφ) (n ∘ φ) b
    (hs.trans_le hB.1) (H.eventually hn) (fun d hd => H.eventually (hdeep d hd))
    hbm (hN.comp H) hBlim⟩

end JSP000299.Certificates
