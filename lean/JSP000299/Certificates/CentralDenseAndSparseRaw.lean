import JSP000299.Certificates.CentralDenseActualClose
import JSP000299.Certificates.CentralSparseFamily

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The true dense family and any certified sparse rectangle together bound
arbitrary integer semigroup sequences in the common low central region.
The initial integer sequence is not assumed to be sparse or dense, and
no convergence of its generators or size profiles is assumed. -/
theorem eventually_integer_upper_of_low_central_box
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    {a₀ a₁ m₀ m₁ : ℝ}
    (hEight : 8/9≤a₀) (hBoundA : a₁≤17/18) (hLowM : 1≤m₀) (hUpM : m₁≤150/144)
    (checked : ∀ F, CentralSparseBox F a₀ a₁ m₀ m₁ → F C₀≤1)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc a₀ a₁ ∧
                           (m k:ℝ)/scale k ∈ Set.Icc m₀ m₁)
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
  let q (k : ℕ) : ℝ×ℝ := ((a k:ℝ)/scale k,(m k:ℝ)/scale k)
  have hk : IsCompact (Set.Icc a₀ a₁ ×ˢ Set.Icc m₀ m₁) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨φ,hφ,hφex⟩ := extraction_of_frequently_atTop hf
  have hφt := hφ.tendsto_atTop
  obtain ⟨V,hV,ψ,hψ,hq⟩ := hk.tendsto_subseq' (show ∃ᶠ k in atTop,
    q (φ k) ∈ Set.Icc a₀ a₁ ×ˢ Set.Icc m₀ m₁ from (hφt.eventually hbox).frequently)
  obtain ⟨χ,hχ,F,p⟩ :=
    JSP000299.exists_realizedPrefixLimit_subsequence (S ∘ φ ∘ ψ) (scale ∘ φ ∘ ψ)
      (hs.comp (hφt.comp hψ.tendsto_atTop))
  let I := φ ∘ ψ ∘ χ
  have hI : Tendsto I atTop atTop := hφt.comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  have hA : Tendsto (fun k => (a (I k):ℝ)/scale (I k)) atTop (𝓝 V.1) := by
    exact ((show Tendsto Prod.fst (𝓝 V) (𝓝 V.1) from continuous_fst.continuousAt).comp hq).comp hχ.tendsto_atTop
  have hM : Tendsto (fun k => (m (I k):ℝ)/scale (I k)) atTop (𝓝 V.2) := by
    exact ((show Tendsto Prod.snd (𝓝 V) (𝓝 V.2) from continuous_snd.continuousAt).comp hq).comp hχ.tendsto_atTop
  have p' : JSP000299.RealizedPrefixLimit (S ∘ I) (scale ∘ I) F := p
  have hCF := p'.moving (fun k => ⌊C₀*scale (I k)⌋₊) C₀
    (JSP000299.tendsto_floor_mul_div (scale ∘ I) p'.scaleTop C₀ (by norm_num))
  have hFx : 1+ε≤F C₀ := ge_of_tendsto hCF (Eventually.of_forall (fun k => hφex (ψ (χ k))))
  have hBoundA' : a₁≤136/144 := by linarith only [hBoundA]
  have hUpper : F C₀≤1 := by
    by_cases hSmall : F (C₀-3*V.1)≤(281:ℝ)/2970
    · have hh := centralSparseBox_of_realized p' (a ∘ I) (m ∘ I) (n ∘ I)
        hEight hBoundA' hLowM hUpM hV.1 hV.2
        (by linarith only [hFx,hε]) hSmall hA hM (hN.comp hI)
        (hI.eventually hn) (fun d hd => hI.eventually (hdeep d hd))
        (hI.eventually hamem) (hI.eventually hmmem) (hI.eventually hmin) (hI.eventually hmax)
      exact checked F hh
    · have hDense : (14:ℝ)/135-1/110≤F (C₀-3*V.1) := by linarith only [lt_of_not_ge hSmall]
      exact actual_dense_rules_out_excess p' (a ∘ I) (m ∘ I) (n ∘ I)
        (by linarith only [hEight,hV.1.1]) (hV.1.2.trans hBoundA)
        (hLowM.trans hV.2.1) (hV.2.2.trans hUpM) hDense
        hA hM (hN.comp hI) (hI.eventually hn) (fun d hd => hI.eventually (hdeep d hd))
        (hI.eventually hamem) (hI.eventually hmmem) (hI.eventually hmin) (hI.eventually hmax)
  linarith only [hUpper,hFx,hε]

#print axioms eventually_integer_upper_of_low_central_box

end JSP000299.Certificates.CentralDense
