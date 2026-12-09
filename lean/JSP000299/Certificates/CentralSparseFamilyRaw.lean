import JSP000299.Certificates.CentralSparseFamily
import JSP000299.PrefixCompactness

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- Exclude any fixed positive excess in an exactly checked sparse box.
The only branch-specific hypothesis is the original sparse-side mass
split. The compactness/realization argument is uniform in the rectangle. -/
theorem no_integer_excess_of_sparseBox
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    {a₀ a₁ m₀ m₁ : ℝ}
    (hEight : 8/9≤a₀) (hBoundA : a₁≤136/144) (hLowM : 1≤m₀) (hUpM : m₁≤150/144)
    (checked : ∀ F, CentralSparseBox F a₀ a₁ m₀ m₁ → F C₀ ≤ 1)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc a₀ a₁ ∧
                           (m k:ℝ)/scale k ∈ Set.Icc m₀ m₁)
    (hex : ∀ᶠ k in atTop, 1+ε ≤
      ((JSP000299.closedPrefix (S k) (⌊C₀*scale k⌋₊)).card:ℝ)/scale k)
    (hsparse : ∀ ζ : ℝ, 0<ζ → ∀ᶠ k in atTop,
      ((JSP000299.closedPrefix (S k) (centralEarlyCap scale a k)).card:ℝ)/scale k ≤ (281:ℝ)/2970+ζ)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀)) : False := by
  let q (k : ℕ) : ℝ×ℝ := ((a k:ℝ)/scale k,(m k:ℝ)/scale k)
  have hk : IsCompact (Set.Icc a₀ a₁ ×ˢ Set.Icc m₀ m₁) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨V,hV,φ,hφ,hq⟩ := hk.tendsto_subseq' (show ∃ᶠ k in atTop,
    q k ∈ Set.Icc a₀ a₁ ×ˢ Set.Icc m₀ m₁ from hbox.frequently)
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
  have hCap := tendsto_integer_earlyCap (a ∘ I) p'.scaleTop (by norm_num : (0:ℝ)≤C₀)
    (by have h := hV.1.2; linarith only [h,hBoundA]) hA
  have hLim := p'.moving (centralEarlyCap (scale ∘ I) (a ∘ I)) (C₀-3*V.1) hCap
  have hsmall : F (C₀-3*V.1) ≤ (281:ℝ)/2970 := by
    by_contra! h
    let ζ : ℝ := (F (C₀-3*V.1)-(281:ℝ)/2970)/2
    have hz : 0<ζ := by dsimp [ζ]; linarith only [h]
    have hL : F (C₀-3*V.1) ≤ (281:ℝ)/2970+ζ :=
      le_of_tendsto hLim (hI.eventually (hsparse ζ hz))
    dsimp [ζ] at hL
    linarith only [h,hL]
  have hP := centralSparseBox_of_realized p' (a ∘ I) (m ∘ I) (n ∘ I)
    hEight hBoundA hLowM hUpM hV.1 hV.2
    (by linarith only [hFx,hε]) hsmall hA hM (hN.comp hI)
    (hI.eventually hn) (fun d hd => hI.eventually (hdeep d hd))
    (hI.eventually hamem) (hI.eventually hmmem) (hI.eventually hmin) (hI.eventually hmax)
  have hcert := checked F hP
  linarith only [hcert,hFx,hε]

/-- For a genuine integer sequence on the sparse side of this central rectangle, every
fixed positive excess is eventually absent; no subsequence hypothesis is
imposed by the input. -/
theorem eventually_integer_upper_of_sparseBox
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    {a₀ a₁ m₀ m₁ : ℝ}
    (hEight : 8/9≤a₀) (hBoundA : a₁≤136/144) (hLowM : 1≤m₀) (hUpM : m₁≤150/144)
    (checked : ∀ F, CentralSparseBox F a₀ a₁ m₀ m₁ → F C₀ ≤ 1)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc a₀ a₁ ∧
                           (m k:ℝ)/scale k ∈ Set.Icc m₀ m₁)
    (hsparse : ∀ ζ : ℝ, 0<ζ → ∀ᶠ k in atTop,
      ((JSP000299.closedPrefix (S k) (centralEarlyCap scale a k)).card:ℝ)/scale k ≤ (281:ℝ)/2970+ζ)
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
  exact no_integer_excess_of_sparseBox (S ∘ φ) (scale ∘ φ) (n ∘ φ) (a ∘ φ) (m ∘ φ)
    hEight hBoundA hLowM hUpM checked (hs.comp hφ') hε (hφ'.eventually hbox) (Eventually.of_forall he)
    (fun ζ hz => hφ'.eventually (hsparse ζ hz)) (hφ'.eventually hn) (fun d hd => hφ'.eventually (hdeep d hd))
    (hφ'.eventually hamem) (hφ'.eventually hmmem) (hφ'.eventually hmin)
    (hφ'.eventually hmax) (hN.comp hφ')

end JSP000299.Certificates
