import JSP000299.Certificates.CentralDenseWholeNeighborhood
import JSP000299.Certificates.CentralSparseH144A134M148

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The entire near-equality rectangle, with no numerical or geometric
profile assumptions beyond the actual integer semigroup data. -/
theorem complete_low_neighborhood
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc (134/144:ℝ) (136/144) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc (148/144:ℝ) (150/144))
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀)) :
    ∀ᶠ k in atTop,
      ((JSP000299.closedPrefix (S k) (⌊C₀*scale k⌋₊)).card:ℝ)/scale k < 1+ε :=
  entire_low_neighborhood S scale n a m
    (fun F q => (CentralSparseH144A134M148.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
    hs hε hbox hn hdeep hamem hmmem hmin hmax hN

#print axioms complete_low_neighborhood

end JSP000299.Certificates.CentralDense
