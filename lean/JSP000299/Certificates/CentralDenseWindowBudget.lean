import JSP000299.Certificates.CentralDenseLocation

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)
local notation "a⋆" => ((14 : ℝ)/15)
local notation "m⋆" => ((28 : ℝ)/27)
local notation "w⋆" => ((14 : ℝ)/135)

noncomputable def outerTotalWidth (A M D : ℝ) : ℝ :=
  (M-A)+(gapLo 7 M D-gapHi 8 A D)+(gapLo 6 M D-gapHi 7 A D)+
    (C₀-gapHi 6 A D)

/-- All true spans fit inside their outer bands. These exact identities
leave room for a strict finite gap margin and a half-total-hole choice,
with no mass estimate on either of the fringes. -/
theorem outer_band_budget {A M w : ℝ} (loc : Location A M w) :
    let ε := w⋆-w
    let D := earlyHoles A M w
    outerTotalWidth A M D≤1+20*ε ∧
      10*A+2*D-N₀≤10*ε ∧ N₀+2*D-9*M≤9*ε ∧
      m⋆-ε≤M ∧ C₀-4*M≤4*ε := by
  let D := earlyHoles A M w
  let u := A+D/2-a⋆
  let v := m⋆-(M-D/2)
  have he := loc.holes_nonneg
  have hu : 3*D/10≤u := loc.u_rank
  have hv : 5*D/18≤v := loc.v_rank
  have hd : 0≤D := he
  have hde : D=M-A-w := rfl
  have huv : u+v=w⋆-w := by dsimp only [u,v]; linarith only [hde]
  have hu0 : 0≤u := by linarith only [hu,hd]
  have hv0 : 0≤v := by linarith only [hv,hd]
  have hU : u≤w⋆-w := by linarith only [huv,hv0]
  have hV : v≤w⋆-w := by linarith only [huv,hu0]
  have huE : u=A+D/2-a⋆ := rfl
  have hvE : v=m⋆-(M-D/2) := rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · change outerTotalWidth A M D≤1+20*(w⋆-w)
    simp only [outerTotalWidth,gapLo,gapHi,Nat.cast_ofNat]
    linarith only [huv,hv0,hd,huE,hvE]
  · change 10*A+2*D-N₀≤10*(w⋆-w)
    linarith only [hU,hd,huE]
  · change N₀+2*D-9*M≤9*(w⋆-w)
    linarith only [hV,hd,hvE]
  · linarith only [hV,hd,hvE]
  · linarith only [hV,hd,hvE]

end JSP000299.Certificates.CentralDense
