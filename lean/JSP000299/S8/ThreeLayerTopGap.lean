import JSP000299.S8.ThreeLayerSetup

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- When A reaches 79/63, the primary forbidden band also bounds the
physical prefix needed in the two-layer score of an early high point.
The new band is a translate by that same genuine selected modulus. -/
theorem no_selected_high_early_from_79_63
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (ha : ∀ᶠ i in atTop, a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hTa : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hAcap : 3*A≤capR) (hAtop : 79/63≤A) (hbad : 1<F capR) :
    ∀ b, 3/2≤b → b≤capR-2*A → ¬SelectedLimit S r b := by
  intro B hb0 hb1 hsel
  obtain ⟨φ,b,hφ,hb,hB⟩ := hsel
  have hf := hφ.tendsto_atTop
  let S' := S ∘ φ
  let r' := r ∘ φ
  let n' := n ∘ φ
  let a' := a ∘ φ
  let p' := RealizedPrefixLimit_on_subsequence p hφ
  have hn' : ∀ᶠ i in atTop, n' i∉S' i := hf.eventually hn
  have hd' : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n' i :=
    fun d hh => hf.eventually (hdiv d hh)
  have hN' : Tendsto (fun i => (n' i:ℝ)/r' i) atTop (𝓝 targetR) := hN.comp hf
  have ha' : ∀ᶠ i in atTop, a' i∈S' i := hf.eventually ha
  have hA' : Tendsto (fun i => (a' i:ℝ)/r' i) atTop (𝓝 A) := hA.comp hf
  have hB' : Tendsto (fun i => (b i:ℝ)/r' i) atTop (𝓝 B) := hB
  have hb' : ∀ᶠ i in atTop, b i∈S' i := hb
  have hSelB := SelectedLimit_of_tendsto b hb' hB'
  have hD := no_selected_gapD p' n' A hn' hd' hN' hz hAcap hbad
  have hc : capR=59/14 := rfl
  have hd : gapD A=135/28-3*A/2 := rfl
  have hBfit : B+A≤3 := by linarith only [hb1,hAtop,hc]
  have hBA : B+A<gapD A := by
    by_contra! h
    exact hD (B+A) h hBfit (hSelB.add_sequence a' ha' hA')
  let U := gapD A-B
  let V := capR-B-A
  have hAU : A≤U := by dsimp only [U]; linarith only [hBA]
  have hAV : A≤V := by dsimp only [V]; linarith only [hb1]
  obtain ⟨hm,_,hu⟩ := realized_standard_prefix_bounds p'
  have hU0 : 0≤U := (by linarith only [hAtop] : 0≤A).trans hAU
  have hF : F V≤U-A := by
    rcases le_total V U with h|h
    · have ht := hu A U hAU
      rw [hz A le_rfl,sub_zero] at ht
      exact (hm h).trans ht
    · have H := profile_constant_of_no_selected_open p' hU0 h (by
        intro x hx0 hx1 hs
        have hsel' := hs.add_sequence b hb' hB'
        apply hD (x+B) (by dsimp only [U] at hx0; linarith only [hx0])
          (by dsimp only [V] at hx1; linarith only [hx1,hAtop,hc])
        exact hsel')
      rw [H]
      have ht := hu A U hAU
      rwa [hz A le_rfl,sub_zero] at ht
  have htrue : TrueAperyModulus F targetR B :=
    certificate_trueAperyModulus_of_prefixLimit p' n' b
      (by linarith only [hb0]) hn' hd' hb' hN' hB'
  have H := two_layer_selected_mass F A B htrue hTa hz
    (by linarith only [hAtop]) hb0 (by linarith only [hb1,hAtop])
    (by linarith only [hc,hAtop,hb0])
  change F capR≤B/2+A/8+F V/2 at H
  dsimp only [U] at hF
  linarith only [H,hF,hd,hAtop,hbad]

end JSP000299.S8
