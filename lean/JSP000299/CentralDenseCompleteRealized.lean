import JSP000299.Certificates.CentralDenseCompleteNeighborhood

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The entire low central rectangle on a genuine realized limit. Rectangle
membership is required only of the two real limits, not of the raw ratios.
In particular no exceptional argument is needed at a closed-box edge. -/
theorem complete_low_neighborhood_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a m n : ℕ→ℕ) {A M : ℝ}
    (hAlo : 134/144≤A) (hAhi : A≤136/144) (hMlo : 148/144≤M) (hMhi : M≤150/144)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hamem : ∀ᶠ i in atTop, a i∈S i) (hmmem : ∀ᶠ i in atTop, m i∈S i)
    (hmin : ∀ᶠ i in atTop, ∀ x∈S i, 0<x → a i≤x)
    (hmax : ∀ᶠ i in atTop, m i≤centralEarlyCap scale a i ∧
      ∀ x∈S i, x≤centralEarlyCap scale a i → x≤m i) :
    F C₀≤1 := by
  by_cases hsmall : F (C₀-3*A)≤(281:ℝ)/2970
  · by_contra! hex
    obtain ⟨i,hi⟩ := low_box_cover A M hAlo hAhi hMlo hMhi
    have aux (A₀ A₁ M₀ M₁ : ℝ)
        (hL : 8/9≤A₀) (hU : A₁≤136/144) (hV : 1≤M₀) (hW : M₁≤150/144)
        (hc : CentralSparseBox F A₀ A₁ M₀ M₁ → F C₀≤1)
        (hr : A ∈ Set.Icc A₀ A₁) (hs : M ∈ Set.Icc M₀ M₁) : False :=
      (not_lt_of_ge (hc (centralSparseBox_of_realized p a m n hL hU hV hW hr hs
        hex hsmall ha hm hN hn hdeep hamem hmmem hmin hmax))) hex
    fin_cases i
    · exact aux (134/144) (135/144) (148/144) (149/144)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH144A134M148.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (134/144) (135/144) (149/144) (150/144)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH144A134M149.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (135/144) (136/144) (148/144) (149/144)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH144A135M148.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (270/288) (271/288) (298/288) (299/288)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => CentralSparse0.sparseBox_upper F (by convert q using 1 <;> norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (270/288) (271/288) (299/288) (300/288)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH288A270M299.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (271/288) (272/288) (298/288) (299/288)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH288A271M298.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
    · exact aux (271/288) (272/288) (299/288) (300/288)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun q => (CentralSparseH288A271M299.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
        ⟨hi.1,hi.2.1⟩ ⟨hi.2.2.1,hi.2.2.2⟩
  · exact actual_dense_rules_out_excess p a m n
      (by linarith only [hAlo]) (by linarith only [hAhi])
      (by linarith only [hMlo]) hMhi
      (by linarith only [lt_of_not_ge hsmall]) ha hm hN hn hdeep hamem hmmem hmin hmax

#print axioms complete_low_neighborhood_realized

end JSP000299.Certificates.CentralDense
