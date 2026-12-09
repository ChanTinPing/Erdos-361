import JSP000299.S8.FourOneCells
import JSP000299.S8.FourTwoFinish
import JSP000299.S8.FivePhaseCell0
import JSP000299.S8.FivePhaseCell1
import JSP000299.S8.FivePhaseCell2

open Filter Topology
namespace JSP000299.S8
open Certificates

theorem four_high_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hA0 : 251/252≤A) (hA1 : A≤59/56) : F capR≤1 := by
  have hc : capR=59/14 := rfl
  let V := capR-3*A
  have hv : V=capR-3*A := rfl
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  by_contra! hb
  have H := four_high_first F A hT hA0 hA1
  change F capR≤9*A/10+F V at H
  have hW : 1-9*A/10<F V := by linarith only [H,hb]
  have hw : 0<F V := by linarith only [hW,hA1]
  have hV0 : A≤V := by linarith only [hv,hc,hA1]
  have hAV : A<V := by
    by_contra! He
    have HH := hz V He
    linarith only [HH,hw]
  have hF : F A<F V := by rw [hz A le_rfl]; exact hw
  obtain ⟨q⟩ := normalizedEarlyProfile_of_realized p n a hn hd ha hN hA hT.positive hAV hF
  rcases four_high_profile_geometry q hA0 hA1 hW with ⟨hg,hk,hAc,hB,hOs⟩|⟨hg,hk,hAc,hOdd⟩
  · exact hb.not_ge (four_one_finish q hg hk hA0 hAc hW hB hOs hT hz)
  · exact hb.not_ge (four_two_finish q hg hk hA0 hAc hOdd hW hz)

theorem five_high_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hA0 : 32/39≤A) (hA1 : A≤59/70) : F capR≤1 := by
  let V := capR-4*A
  have hv : V=capR-4*A := rfl
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  by_contra! hb
  have H := five_first_four F A hT (by linarith only [hA0]) hA1
  change F capR≤7*A/6+F V at H
  have hW : fiveW A<F V := by unfold fiveW; linarith only [H,hb]
  have hw : 0<F V := by unfold fiveW at hW; linarith only [hW,hA1]
  have hAV : A<V := by
    by_contra! He
    have HH := hz V He
    linarith only [HH,hw]
  have hF : F A<F V := by rw [hz A le_rfl]; exact hw
  obtain ⟨q⟩ := normalizedEarlyProfile_of_realized p n a hn hd ha hN hA hT.positive hAV hF
  obtain ⟨hg,hk,H1,H2,HL,HU⟩ := five_high_profile_geometry q hA0 hA1 hW
  rcases hk with hk|hk
  · obtain ⟨hAl,hAh⟩ := H1 hk
    by_cases HH : A≤1740/2093
    · exact hb.not_ge (five_phase_cell0 q hg hk hA0 hA1 hT hW hz HL HU hAl HH)
    · exact hb.not_ge (five_phase_cell1 q hg hk hA0 hA1 hT hW hz HL HU (lt_of_not_ge HH).le hAh)
  · exact hb.not_ge (five_phase_cell2 q hg hk hA0 hA1 hT hW hz HL HU hA0 (H2 hk))

end JSP000299.S8
