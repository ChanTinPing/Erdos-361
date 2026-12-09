import JSP000299.Certificates.CentralBaseline
import JSP000299.Certificates.CentralSparse0

namespace JSP000299.Certificates.CentralSparse0

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)
local notation "A₀" => ((15 : ℝ)/16)
local notation "A₁" => ((271 : ℝ)/288)
local notation "M₀" => ((149 : ℝ)/144)
local notation "M₁" => ((299 : ℝ)/288)
local notation "W₀" => ((1 : ℝ)/16)
local notation "D₀" => (2*(M₁-A₀-W₀))

/-- The named mathematical inputs to the actual positive-weight sparse grid
support. The subsequent raw theorem builds all three auxiliary geometric
facts from genuine semigroup limits and the sparse-side mass split. -/
structure PhysicalProfile (F : ℝ→ℝ) where
  base : CentralBaseline F N₀ C₀ A₀ A₁ M₀ M₁ W₀
  gap : ∀ (j r k₀ k : ℕ), 2≤j → 0<k → ∀ {s t : ℝ}, 0≤s → s≤t →
    (N₀-(r:ℝ)*A₀-((j:ℝ)+(k₀:ℝ))*M₀+D₀)/(k:ℝ)≤s →
    t≤(N₀-((j:ℝ)+(r:ℝ))*A₁-(k₀:ℝ)*M₁-D₀)/(k:ℝ) →
    F t=F s
  small : F (371/288) ≤ 281/2970
  growth : F (299/288)+F (371/288) ≤ F (299/144)-F (15/8)

def physicalRow (F : ℝ→ℝ) (i : Fin 331) : Prop :=
  SparseTerms.value (prefixAt F C₀ 288 ∘ originalIndex) (cert.rows i) ≤ cert.rhs i

end JSP000299.Certificates.CentralSparse0
