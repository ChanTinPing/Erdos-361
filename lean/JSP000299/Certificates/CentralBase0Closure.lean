import JSP000299.Certificates.CentralSelectedLimits
import JSP000299.PrefixCompactness
import JSP000299.Certificates.CentralPlateau
import JSP000299.Certificates.CentralGeometry

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The actual early cap after removing three copies of the least generator
from the physical cap. -/
noncomputable def centralEarlyCap (scale : ℕ→ℝ) (a : ℕ→ℕ) (k : ℕ) : ℕ :=
  ⌊C₀*scale k⌋₊ - 3*a k

theorem centralEarlyGeometry_of_original
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ→ℕ) {A M : ℝ}
    (hA : C₀/5≤A) (hAhi : A≤1) (hM : 0≤M)
    (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k∈S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M)) :
    CentralGeometry F C₀ A M (1-A) := by
  have hpos : 0<A := by linarith only [hA]
  have hmono := (realized_standard_prefix_bounds p).1
  have hzero := realized_prefix_vanish_to_least p a hmin ha
  have hAM := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hpos hn hdeep hamem hN ha
  have hE : Tendsto (fun k => (centralEarlyCap scale a k:ℝ)/scale k) atTop (𝓝 (C₀-3*A)) :=
    tendsto_integer_earlyCap a p.scaleTop (by norm_num) (by linarith only [hAhi]) ha
  refine ⟨?_,?_,?_,(centralEarlyMass hA hAhi hAM hex).le⟩
  · intro s t hs hst ht
    exact realized_prefix_plateau_of_earlyMax p m (centralEarlyCap scale a)
      hm hE hmax (hM.trans hs) hs hst ht
  · intro s t hs hst ht
    by_contra hne
    have hinc : F s<F t := lt_of_le_of_ne (hmono hst) (fun h => hne h.symm)
    have hsp : 0<s := by linarith only [hAhi,hs]
    obtain ⟨B,hB,hMB⟩ := exists_trueAperyModulus_of_prefix_growth p n hsp hst hinc hn hdeep hN
    exact (not_lt_of_ge (centralGapThree_of_modulus hAhi (hs.trans hB.1)
      (hB.2.trans ht) hzero hMB)) hex
  · intro s t hs hst ht
    by_contra hne
    have hinc : F s<F t := lt_of_le_of_ne (hmono hst) (fun h => hne h.symm)
    have hsp : 0<s := by linarith only [hAhi,hs]
    obtain ⟨B,hB,hMB⟩ := exists_trueAperyModulus_of_prefix_growth p n hsp hst hinc hn hdeep hN
    exact (not_lt_of_ge (centralGapTwo_of_modulus hAhi (hs.trans hB.1)
      (hB.2.trans ht) hzero hMB)) hex

/-- No positive excess survives in the first central rectangle. All four
geometric inputs are derived from actual integer data, not assumed rows. -/
theorem CentralBase0.no_excess_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ→ℕ) {A M : ℝ}
    (haBox : 65/72≤A ∧ A≤131/144) (hmBox : 37/36≤M ∧ M≤149/144)
    (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M)) : False := by
  have ga := centralEarlyGeometry_of_original p n a m (by linarith [haBox.1])
    (by linarith [haBox.2]) (by linarith [hmBox.1]) hex hn hdeep hamem hmin hmax hN ha hm
  have g : CentralGeometry F C₀ A M (13/144) :=
    ⟨ga.beforeTop,ga.gapThree,ga.gapTwo,(by linarith [haBox.2] : (13:ℝ)/144≤1-A).trans ga.early⟩
  have h := of_realized p n a m haBox hmBox hn hdeep hamem hmmem hmin hN ha hm g
  norm_num at h
  linarith only [h,hex]

/-- Raw asymptotic exclusion for the actual first central rectangle. Neither
the convergence of the parameters, the existence of the prefix profile, nor
the local analytic inequalities are inputs. The rectangle bounds are those
of the certified H144 cell (130,148). -/
theorem CentralBase0.no_integer_excess
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc (65/72 : ℝ) (131/144) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc (37/36 : ℝ) (149/144))
    (hex : ∀ᶠ k in atTop, 1+ε ≤
      ((JSP000299.closedPrefix (S k) (⌊C₀*scale k⌋₊)).card:ℝ)/scale k)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀)) : False := by
  let q (k : ℕ) : ℝ×ℝ := ((a k:ℝ)/scale k,(m k:ℝ)/scale k)
  have hk : IsCompact (Set.Icc (65/72 : ℝ) (131/144) ×ˢ Set.Icc (37/36 : ℝ) (149/144)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨V,hV,φ,hφ,hq⟩ := hk.tendsto_subseq' (show ∃ᶠ k in atTop,
    q k ∈ Set.Icc (65/72 : ℝ) (131/144) ×ˢ Set.Icc (37/36 : ℝ) (149/144) from hbox.frequently)
  obtain ⟨ψ,hψ,F,p⟩ :=
    JSP000299.exists_realizedPrefixLimit_subsequence (S ∘ φ) (scale ∘ φ) (hs.comp hφ.tendsto_atTop)
  let I := φ ∘ ψ
  have hI : Tendsto I atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hA : Tendsto (fun k => (a (I k):ℝ)/scale (I k)) atTop (𝓝 V.1) := by
    exact ((show Tendsto Prod.fst (𝓝 V) (𝓝 V.1) from continuous_fst.continuousAt).comp hq).comp hψ.tendsto_atTop
  have hM : Tendsto (fun k => (m (I k):ℝ)/scale (I k)) atTop (𝓝 V.2) := by
    exact ((show Tendsto Prod.snd (𝓝 V) (𝓝 V.2) from continuous_snd.continuousAt).comp hq).comp hψ.tendsto_atTop
  have p' : JSP000299.RealizedPrefixLimit (S ∘ I) (scale ∘ I) F := p
  have hCF := p'.moving (fun k => ⌊C₀*scale (I k)⌋₊) C₀
    (JSP000299.tendsto_floor_mul_div (scale ∘ I) p'.scaleTop C₀ (by norm_num))
  have hFx : 1+ε ≤ F C₀ := ge_of_tendsto hCF (hI.eventually hex)
  exact no_excess_realized p' (n ∘ I) (a ∘ I) (m ∘ I) hV.1 hV.2
    (by linarith only [hFx,hε]) (hI.eventually hn) (fun d hd => hI.eventually (hdeep d hd))
    (hI.eventually hamem) (hI.eventually hmmem) (hI.eventually hmin) (hI.eventually hmax)
    (hN.comp hI) hA hM

/-- For a genuine integer sequence in the first central rectangle, every
fixed positive excess is eventually absent; no subsequence hypothesis is
imposed by the input. -/
theorem CentralBase0.eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc (65/72 : ℝ) (131/144) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc (37/36 : ℝ) (149/144))
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀)) :
    ∀ᶠ k in atTop,
      ((JSP000299.closedPrefix (S k) (⌊C₀*scale k⌋₊)).card:ℝ)/scale k < 1+ε := by
  by_contra h
  have hf := not_eventually.mp h
  simp only [not_lt] at hf
  obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hf
  have hφ' := hφ.tendsto_atTop
  exact no_integer_excess (S ∘ φ) (scale ∘ φ) (n ∘ φ) (a ∘ φ) (m ∘ φ)
    (hs.comp hφ') hε (hφ'.eventually hbox) (Eventually.of_forall he)
    (hφ'.eventually hn) (fun d hd => hφ'.eventually (hdeep d hd))
    (hφ'.eventually hamem) (hφ'.eventually hmmem) (hφ'.eventually hmin)
    (hφ'.eventually hmax) (hN.comp hφ')

end JSP000299.Certificates
