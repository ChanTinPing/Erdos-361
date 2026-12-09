import JSP000299.Certificates.FiveSevenPhaseProfiles
import JSP000299.Certificates.SixLayerForbidden

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates.FiveSeven
local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

structure SixPhaseGrid (m g : ℕ) where
  boundary : Fin (m+1)→ℚ
  checked : ∀ (i : Fin m) {A : ℝ}
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ},
    (boundary i.castSucc:ℝ)≤A → A≤(boundary i.succ:ℝ) →
    JSP000299.RealizedPrefixLimit S r F → SixForbiddenProfile S r F A g →
    (∀ Q : ℕ,0<Q→TruePhaseProfile N₀ C₀ A Q (aperyMass F A ∘ phaseTime C₀ A Q)) →
    Monotone (aperyMass F A) → F (C₀-6*A)=0 → F C₀≤1

theorem SixPhaseGrid.bound {m g : ℕ} (d : SixPhaseGrid m g) (hpos : 0<m)
    {A : ℝ} {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (hLo : (d.boundary 0:ℝ)≤A) (hHi : A≤(d.boundary (Fin.last m):ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A g)
    (hP : ∀ Q : ℕ,0<Q→TruePhaseProfile N₀ C₀ A Q (aperyMass F A ∘ phaseTime C₀ A Q))
    (hM : Monotone (aperyMass F A)) (hT : F (C₀-6*A)=0) : F C₀≤1 := by
  let b (k : ℕ) : ℝ := if h : k<m+1 then (d.boundary ⟨k,h⟩:ℝ) else 0
  have he (j : Fin (m+1)) : b j.val=(d.boundary j:ℝ) := by simp only [b,dif_pos j.isLt]
  have h0 : b 0≤A := by rw [←he (0 : Fin (m+1))] at hLo; simpa only [Fin.val_zero] using hLo
  have hm : A≤b m := by rw [←he (Fin.last m)] at hHi; simpa only [Fin.val_last] using hHi
  obtain ⟨i,hi,hl,hr⟩ := exists_adjacent b A m hpos h0 hm
  let j : Fin m := ⟨i,hi⟩
  have hl' : (d.boundary j.castSucc:ℝ)≤A := by rw [←he j.castSucc]; exact hl
  have hr' : A≤(d.boundary j.succ:ℝ) := by rw [←he j.succ]; exact hr
  exact d.checked j hl' hr' p src hP hM hT

/-- All true six-layer profiles on the ordinary exceptional band. The two
parity arrays exhaust the actual selected subsequence and pay only
disjoint subsets of the physical unavailable slots. -/
theorem six_exception_of_checked_grid
    (stepOneSix : SixPhaseGrid 50 1) (stepTwoSix : SixPhaseGrid 50 2)
    (oneLo : stepOneSix.boundary 0=2/3) (oneHi : stepOneSix.boundary (Fin.last 50)=37/54)
    (twoLo : stepTwoSix.boundary 0=2/3) (twoHi : stepTwoSix.boundary (Fin.last 50)=133/198)
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ}
    (hAB : 2/3≤A ∧ A≤37/54)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i ∧ a i∈S i ∧ ∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    F C₀≤1 := by
  by_contra! hF
  obtain ⟨φ,g,hφ,src⟩ := sixLayer_forbidden_from_excess p n a hAB.1 hAB.2 hF hn hd ha hN hA
  have H := hφ.tendsto_atTop
  let p' := RealizedPrefixLimit_on_subsequence p hφ
  have hA0 : 0<A := by linarith only [hAB.1]
  have hn' := H.eventually hn
  have hd' (d : ℕ) (h : 0<d) := H.eventually (hd d h)
  have ha0 := H.eventually (ha.mono (fun _ hh=>hh.1))
  have ham := H.eventually (ha.mono (fun _ hh=>hh.2.1))
  have hmin := H.eventually (ha.mono (fun _ hh=>hh.2.2))
  have hN' := hN.comp H
  have hA' := hA.comp H
  have hP (Q : ℕ) (hq : 0<Q) := truePhaseProfile_of_actual p' (n ∘ φ) (a ∘ φ)
    (by norm_num : C₀<N₀) hA0 hq hn' hd' ha0 ham hmin hN' hA'
  have hM := (JSP000299.certificate_trueAperyModulus_of_prefixLimit p' (n ∘ φ) (a ∘ φ) hA0
    hn' hd' ham hN' hA').monotone
  have hZ := realized_prefix_vanish_to_least p a (ha.mono (fun _ hh=>hh.2.2)) hA
  have hT : F (C₀-6*A)=0 := hZ _ (by linarith only [hAB.1])
  rcases src.step with h|⟨h,hA2⟩ <;> subst g
  · exact (not_lt_of_ge (stepOneSix.bound (by decide) (by simpa [oneLo] using hAB.1)
      (by rw [oneHi]; norm_num; exact hAB.2) p' src hP hM hT)) hF
  · exact (not_lt_of_ge (stepTwoSix.bound (by decide) (by simpa [twoLo] using hAB.1)
      (by rw [twoHi]; norm_num; exact hA2) p' src hP hM hT)) hF

#print axioms six_exception_of_checked_grid

end JSP000299.Certificates.FiveSeven
