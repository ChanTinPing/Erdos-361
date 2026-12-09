import JSP000299.Certificates.QuarterActualProfile
import JSP000299.Certificates.FiveSevenOrdinary5
import JSP000299.Certificates.FiveSevenOrdinary6
import JSP000299.Certificates.FiveSevenOrdinary7
import Mathlib.Tactic.IntervalCases

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates.FiveSeven

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

def unresolvedPhaseRange (β : ℝ) : Prop :=
  exceptional5 β ∨ exceptional6 β ∨ exceptional7 β

/-- The verified ordinary cells exclude excess from real integer profiles
through the entire five-to-seven layer interval except for four explicit
phase ranges. No convergence or phase axiom is needed beyond the genuine
integer-prefix limits supplied by the calling compactness argument. -/
theorem ordinary_of_actual
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ}
    (hLo : C₀/8≤A) (hHi : A≤C₀/5)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hmin : ∀ᶠ i in atTop,∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    F C₀≤1 ∨ unresolvedPhaseRange A := by
  have hAL : 0<A := by linarith only [hLo]
  have hFam := actualQuarter_family p n a hAL hn hd ha0 ha hmin hN hA
  have zero := realized_prefix_vanish_to_least p a hmin hA
  have hCases : ∃ L : ℕ, 5≤L ∧ L≤7 ∧ C₀/((L:ℝ)+1)≤A ∧ A≤C₀/(L:ℝ) := by
    by_cases h7 : A≤C₀/7
    · exact ⟨7,by decide,by decide,by norm_num at hLo ⊢ <;> linarith only [hLo],by simpa using h7⟩
    · by_cases h6 : A≤C₀/6
      · exact ⟨6,by decide,by decide,by norm_num at h7 ⊢; linarith only [h7],
          by simpa using h6⟩
      · exact ⟨5,by decide,by decide,by norm_num at h6 ⊢; linarith only [h6],
          by simpa using hHi⟩
  obtain ⟨L,hL0,hL1,hLa,hLz⟩ := hCases
  have hL : 0<L := by omega
  have hLp : (0:ℝ)<L := by exact_mod_cast hL
  have hCap : (L:ℝ)*A≤C₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hLp).1 hLz
  have hTail : F (C₀-(L:ℝ)*A)=0 := by
    apply zero
    have H := (div_le_iff₀ (by positivity : (0:ℝ)<(L:ℝ)+1)).1 hLa
    linarith only [H,show A*((L:ℝ)+1)=(L:ℝ)*A+A by ring]
  have he := sum_actualQuarter F A L
  rw [hTail,sub_zero] at he
  have q := hFam.ordinary hAL.le L hL hCap
  interval_cases L
  · have H := layer5_ordinary_upper (β:=A) (by norm_num at hLa ⊢ <;> linarith only [hLa])
      (by norm_num at hLz ⊢ <;> linarith only [hLz]) q
    rcases H with h|h
    · exact Or.inl (he ▸ h)
    · exact Or.inr (Or.inl h)
  · have H := layer6_ordinary_upper (β:=A) (by norm_num at hLa ⊢ <;> linarith only [hLa])
      (by norm_num at hLz ⊢ <;> linarith only [hLz]) q
    rcases H with h|h
    · exact Or.inl (he ▸ h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have H := layer7_ordinary_upper (β:=A) (by norm_num at hLa ⊢ <;> linarith only [hLa])
      (by norm_num at hLz ⊢ <;> linarith only [hLz]) q
    rcases H with h|h
    · exact Or.inl (he ▸ h)
    · exact Or.inr (Or.inr (Or.inr h))

#print axioms ordinary_of_actual

end JSP000299.Certificates.FiveSeven
