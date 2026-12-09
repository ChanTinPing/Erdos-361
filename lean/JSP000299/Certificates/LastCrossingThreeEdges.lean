import JSP000299.Certificates.LastCrossingLargeMultiplicity

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- Three ordinary Apéry rows already pay the entire low edge of the
three-layer region. The only remaining three-layer geometry is above
10/9 in the normalized least positive generator. -/
theorem lastCrossing_three_low
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hLo : C₀/4≤A) (hHi : A≤10/9) :
    F C₀≤1 := by
  have hApos : 0<A := by linarith only [hLo]
  have hq := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hApos hn hd ha hN hA
  let z0 := aperyMass F A C₀
  let z1 := aperyMass F A (C₀-A)
  let z2 := aperyMass F A (C₀-2*A)
  have H₁ := JSP000299.apery_two_threshold_row F hq 1 2 (C:=C₀) (D:=C₀-A)
    (by norm_num) (by linarith only [hHi]) (by norm_num; linarith only [hLo])
  have H₂ := JSP000299.apery_two_threshold_row F hq 2 1 (C:=C₀) (D:=C₀-2*A)
    (by norm_num) (by linarith only [hHi]) (by norm_num; linarith only [hLo])
  have H₃ := JSP000299.apery_two_threshold_row F hq 5 0 (C:=C₀-2*A) (D:=0)
    (by linarith only [hHi]) le_rfl (by norm_num; linarith only [hLo])
  change ((1:ℕ):ℝ)*z0+((2:ℕ):ℝ)*z1≤A at H₁
  change ((2:ℕ):ℝ)*z0+((1:ℕ):ℝ)*z2≤A at H₂
  change ((5:ℕ):ℝ)*z2+((0:ℕ):ℝ)*aperyMass F A 0≤A at H₃
  norm_num at H₁ H₂ H₃
  have hzT : F (C₀-2*A-A)=0 := hz _ (by linarith only [hLo])
  have he : z0+z1+z2=F C₀ := by
    dsimp only [z0,z1,z2,aperyMass]
    rw [show C₀-A-A=C₀-2*A by ring,hzT,sub_zero]
    ring
  linarith only [H₁,H₂,H₃,he,hHi]

/-- At the upper edge of the three-layer band the genuine element 2a
itself lies in the adjustable forbidden interval. Together with the
one- and two-layer results this handles all A≥4/3. -/
theorem lastCrossing_large_generator
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hLo : 4/3≤A) :
    F C₀≤1 := by
  by_cases hL1 : C₀/2≤A
  · exact lastCrossing_one_layer p n a A hn hd ha hN hA hz hL1
  by_cases hL2 : C₀/3≤A
  · exact lastCrossing_two_layers p n a A hn hd ha hN hA hz hL2 (lt_of_not_ge hL1).le
  by_contra! hbad
  have hm := (JSP000299.SelectedLimit_of_tendsto a ha hA).twice
  exact lastCrossingGap_excluded p n A (2*A) hn hd hN hz hbad
    (by linarith only [hLo]) (by unfold lastCrossingGap; linarith only [hLo])
    (by linarith only [lt_of_not_ge hL2]) hm

#print axioms lastCrossing_three_low
#print axioms lastCrossing_large_generator

end JSP000299.Certificates
