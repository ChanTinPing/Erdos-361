import JSP000299.AdjustableGapLimit
import JSP000299.SmallCrossingExceptions67
import JSP000299.RepeatedEndpointLimit

open Filter Topology

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def lastCrossingGap (A : ℝ) : ℝ := (N₀-3*A)/2

theorem lastCrossingGap_excluded
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A b : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hz : ∀ t≤A,F t=0) (hbad : 1<F C₀) (hb : 0<b)
    (hD : lastCrossingGap A≤b) (h3 : b≤3) :
    ¬JSP000299.SelectedLimit S r b := by
  have hu := (realized_standard_prefix_bounds p).2.2
  exact JSP000299.no_selectedLimit_of_adjustable_cap_test p n 3 (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    hn hd hN hz hu hbad hb (by simpa only [Nat.cast_ofNat] using h3)
    (by unfold lastCrossingGap at hD; norm_num; linarith only [hD])

/-- One true Apéry layer (or an empty cap) has no excess. -/
theorem lastCrossing_one_layer
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (h1layer : C₀/2≤A) :
    F C₀≤1 := by
  have hA0 : 0<A := by linarith only [h1layer]
  by_contra! hbad
  by_cases h3 : A≤3
  · have hD : lastCrossingGap A≤A := by unfold lastCrossingGap; linarith only [h1layer]
    exact lastCrossingGap_excluded p n A A hn hd hN hz hbad hA0 hD h3
      (JSP000299.SelectedLimit_of_tendsto a ha hA)
  · by_cases hcap : C₀≤A
    · have he := hz _ hcap
      linarith only [he,hbad]
    · have H := JSP000299.repeated_fixedWindow_endpoint_bound p n 3 (by decide)
        hA0 (lt_of_not_ge hcap).le hn hN
      rw [hz A le_rfl,sub_zero] at H
      have HB : max (N₀-3*A) (3*C₀-N₀)≤3 := by
        apply max_le <;> linarith only [lt_of_not_ge h3]
      linarith only [H.trans HB,hbad]

/-- Two true layers, including the dense early regime. A direct shifted
endpoint bound pays the latter without a separate Lev-rank argument. -/
theorem lastCrossing_two_layers
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hLo : C₀/3≤A) (hHi : A≤C₀/2) :
    F C₀≤1 := by
  by_contra! hbad
  obtain ⟨hF,_,hLip⟩ := realized_standard_prefix_bounds p
  let D := lastCrossingGap A
  have dEq : D=(N₀-3*A)/2 := rfl
  have hA0 : 0<A := by linarith only [hLo]
  have hq := JSP000299.certificate_trueAperyModulus_of_prefixLimit p n a hA0 hn hd ha hN hA
  have hA5 : A<N₀/5 := by
    by_contra! h
    exact lastCrossingGap_excluded p n A A hn hd hN hz hbad hA0
      (by linarith only [dEq,h]) (by linarith only [hHi])
      (JSP000299.SelectedLimit_of_tendsto a ha hA)
  have hD0 : 0<D := by linarith only [dEq,hA5]
  have hFD : F (C₀-A)≤F D := by
    rcases le_total (C₀-A) D with h|h
    · exact hF h
    · have eq := JSP000299.profile_constant_of_no_selected_open p hD0.le h
        (fun b h1 h2 => lastCrossingGap_excluded p n A b hn hd hN hz hbad
          (hD0.trans h1) h1.le (by linarith only [h2,hLo]))
      exact eq.le
  have h2 : F (C₀-A-A)=0 := hz _ (by linarith only [hLo])
  have rm2 : aperyMass F A (C₀-A)=F (C₀-A) := by unfold aperyMass; rw [h2,sub_zero]
  have rm1 : aperyMass F A C₀=F C₀-F (C₀-A) := rfl
  have hMinus : 0≤C₀-A := by linarith only [hHi]
  by_cases h15 : A≤3/2
  · let Y : ℝ := N₀+A-2*C₀
    have hY : Y=N₀+A-2*C₀ := rfl
    have y0 : 0≤Y := by linarith only [hY,hLo]
    have y1 : F (Y-A)=0 := hz _ (by linarith only [hY,hLo])
    have hR1 := JSP000299.apery_two_threshold_row F hq 2 1 (C:=C₀) (D:=Y)
      (by norm_num) y0 (by norm_num; linarith only [hY])
    have hR2 := JSP000299.apery_two_threshold_row F hq 1 2 (C:=C₀) (D:=C₀-A)
      (by norm_num) hMinus (by norm_num; linarith only [hLo])
    have ry : aperyMass F A Y=F Y := by unfold aperyMass; rw [y1,sub_zero]
    rw [rm1,ry] at hR1
    rw [rm1,rm2] at hR2
    norm_num at hR1 hR2
    rcases le_total Y D with h|h
    · have hC := hLip Y D h
      linarith only [hC,hR1,hR2,hFD,hbad,dEq,hY,hLo]
    · have hC := hF h
      linarith only [hC,hR1,hR2,hFD,hbad,h15]
  · have hR := JSP000299.apery_two_threshold_row F hq 2 1 (C:=C₀) (D:=C₀-A)
      (by norm_num) hMinus (by norm_num; linarith only [lt_of_not_ge h15])
    rw [rm1,rm2] at hR
    norm_num at hR
    by_cases h16 : A≤8/5
    · have hR' := JSP000299.apery_two_threshold_row F hq 0 4 (C:=C₀) (D:=C₀-A)
        (by norm_num) hMinus (by norm_num; linarith only [lt_of_not_ge h15])
      rw [rm1,rm2] at hR'
      norm_num at hR'
      linarith only [hR,hR',h16,hbad]
    · have hAD : A≤D := by linarith only [dEq,hA5]
      have H := JSP000299.repeated_fixedWindow_endpoint_bound p n 5 (by decide) hA0 hAD hn hN
      rw [hz A le_rfl,sub_zero] at H
      have H' : max (N₀-5*A) (5*D-N₀)≤5*(2-A) := by
        apply max_le <;> linarith only [dEq,lt_of_not_ge h16]
      change 5*F D≤max (N₀-5*A) (5*D-N₀) at H
      linarith only [H.trans H',hFD,hR,hbad]

#print axioms lastCrossing_one_layer
#print axioms lastCrossing_two_layers

end JSP000299.Certificates
