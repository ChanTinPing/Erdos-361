import JSP000299.Certificates.CentralPhase
import Mathlib.Tactic

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- The exact strengthened early-mass bound. The two missing masses share
one phase arc, so the larger coefficient 5/13 pays their *joint* cost. -/
theorem strong_early_mass_of_phase {F : ℝ→ℝ} {A : ℝ}
    (haL : 8/9≤A) (haU : A≤1)
    (hmod : TrueAperyModulus F N₀ A)
    (hArc : let δ : ℝ := 3-3*A
      (aperyMass F A (C₀-A)-aperyMass F A (C₀-A-δ))+
       (aperyMass F A (C₀-2*A)-aperyMass F A (C₀-2*A-δ)) ≤ δ)
    (hex : 1 < F C₀) : (3*A-2)/13 < F (C₀-3*A) := by
  let d : ℝ := 3-3*A
  let x := aperyMass F A C₀
  let y := aperyMass F A (C₀-A)
  let z := aperyMass F A (C₀-2*A)
  let y' := aperyMass F A (C₀-A-d)
  let z' := aperyMass F A (C₀-2*A-d)
  have hd : 0≤d := by dsimp [d]; linarith only [haU]
  have hzN : 0≤z-z' := by
    exact sub_nonneg.mpr (hmod.monotone (sub_le_self _ hd))
  have h1 : x+x+z'≤A := by
    have h := hmod.targetWindow [C₀,C₀,C₀-2*A-d] (by
      norm_num [List.forall_mem_cons]
      dsimp [d]; linarith only [haL])
      (by norm_num [List.sum_cons]; dsimp [d]; linarith)
    simpa only [x,z',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,add_assoc] using h
  have h2 : x+y+y'≤A := by
    have h := hmod.targetWindow [C₀,C₀-A,C₀-A-d] (by
      norm_num [List.forall_mem_cons]
      constructor <;> linarith only [haL,haU])
      (by norm_num [List.sum_cons]; dsimp [d]; linarith)
    simpa only [x,y,y',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h
  have h3 : y+z+z+z≤A := by
    have h := hmod.targetWindow [C₀-A,C₀-2*A,C₀-2*A,C₀-2*A] (by
      norm_num [List.forall_mem_cons]
      constructor <;> linarith only [haU])
      (by norm_num [List.sum_cons]; linarith only [haL])
    simpa only [y,z,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h
  have hD : (y-y')+(z-z')≤d := hArc
  have hsum : x+y+z=F C₀-F (C₀-3*A) := by
    dsimp only [x,y,z,aperyMass]
    rw [show C₀-A-A=C₀-2*A by ring,show C₀-2*A-A=C₀-3*A by ring]
    ring
  have hD' : (y-y')+(z-z')≤3-3*A := hD
  linarith only [h1,h2,h3,hsum,hD',hzN,hex]

theorem realized_strong_early_mass
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a : ℕ→ℕ) {A : ℝ}
    (hla : 8/9≤A) (hha : A≤1)
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hamem : ∀ᶠ k in atTop, a k∈S k)
    (hmod : TrueAperyModulus F N₀ A) (hex : 1<F C₀) :
    (3*A-2)/13 < F (C₀-3*A) :=
  strong_early_mass_of_phase hla hha hmod
    (realized_two_apery_arc_budget p a (by linarith only [hla])
      (by linarith only [hha]) (by linarith only [hla]) (by linarith only [hla]) ha hamem) hex

end JSP000299.Certificates
