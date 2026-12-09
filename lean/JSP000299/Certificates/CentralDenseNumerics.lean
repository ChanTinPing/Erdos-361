import Mathlib.Tactic

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)
local notation "w⋆" => ((14 : ℝ)/135)

/-- Direct core counts are sufficient. There is no need to estimate
the two untranslated fringes or prove they have disjoint preimages. -/
theorem core_mass_slack {A D ε w : ℝ}
    (ha : A≤17/18) (he : ε≤1/110) (hD : D≤45*ε/26)
    (hw : w=w⋆-ε) :
    7/75<w ∧ 3/20<2*w-2*D ∧ 3/20<3*w-D ∧
      3/20<min (C₀-4*A-2*D) (4*w) ∧
      10*ε≤1/11 ∧ D+10*ε<107/1000 := by
  refine ⟨?_,?_,?_,lt_min ?_ ?_,?_,?_⟩ <;> linarith only [ha,he,hD,hw]

/-- Explicit strict inequalities for the relevant two smallest-hole
seeds. For the repeated first band use (2w-2D) directly. -/
theorem seed_length_slack {ε x y p : ℝ}
    (he : ε≤1/110) (hx : 7/75<x) (hy : 3/20<y) (hp : p≤107/1000) :
    10*ε<x+y-p := by linarith only [he,hx,hy,hp]

/-- Endpoints which orient the three mixed inequalities. The first
two slot multisets have total anchor weight 9; the third has weight 6
plus the cap band, and is strictly to the other side of the target. -/
theorem mixed_orientation_slack
    {A M D ε a₁ a₂ a₃ b₁ b₂ b₃ b₄ p₁ p₂ p₃ : ℝ}
    (ha : A≤17/18) (hm : 1≤M) (he : ε≤1/110) (hD : D≤45*ε/26)
    (ha₁ : a₁≤A) (ha₂ : a₂≤2*A) (ha₃ : a₃≤3*A)
    (hb₁ : M≤b₁) (hb₂ : 2*M≤b₂) (hb₃ : 3*M≤b₃)
    (hb₄ : C₀-4*ε-2*D≤b₄)
    (hp₁ : p₁≤107/1000) (hp₂ : p₂≤107/1000) (hp₃ : p₃≤107/1000) :
    a₁+a₂+2*a₃+p₁<N₀ ∧ 2*a₁+2*a₂+a₃+p₂<N₀ ∧
      N₀<b₁+b₂+b₃+b₄-p₃ := by
  refine ⟨?_,?_,?_⟩
  · linarith only [ha,ha₁,ha₂,ha₃,hp₁]
  · linarith only [ha,ha₁,ha₂,ha₃,hp₂]
  · linarith only [hm,he,hD,hb₁,hb₂,hb₃,hb₄,hp₃]

end JSP000299.Certificates.CentralDense
