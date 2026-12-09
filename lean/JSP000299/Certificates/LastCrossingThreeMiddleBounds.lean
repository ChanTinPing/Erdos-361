import JSP000299.Certificates.LastCrossingThreeEdges

open Filter Topology
namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem lastCrossingThree_earlyMass (F : ℝ→ℝ) (A : ℝ)
    (hq : TrueAperyModulus F N₀ A) (hz : ∀ t≤A,F t=0)
    (hLo : 10/9≤A) (hHi : A≤4/3) (hbad : 1<F C₀) :
    4/3-A<F (C₀-2*A) := by
  let z0 := aperyMass F A C₀
  let z1 := aperyMass F A (C₀-A)
  let z2 := aperyMass F A (C₀-2*A)
  have H₁ := JSP000299.apery_two_threshold_row F hq 1 2 (C:=C₀) (D:=C₀-A)
    (by norm_num) (by linarith only [hHi]) (by norm_num; linarith only [hLo])
  have H₂ := JSP000299.apery_two_threshold_row F hq 2 1 (C:=C₀) (D:=C₀-2*A)
    (by norm_num) (by linarith only [hHi]) (by norm_num; linarith only [hLo])
  change ((1:ℕ):ℝ)*z0+((2:ℕ):ℝ)*z1≤A at H₁
  change ((2:ℕ):ℝ)*z0+((1:ℕ):ℝ)*z2≤A at H₂
  norm_num at H₁ H₂
  have hzT : F (C₀-2*A-A)=0 := hz _ (by linarith only [hLo])
  have hz2 : z2=F (C₀-2*A) := by simp [z2,aperyMass,hzT]
  have he : z0+z1+z2=F C₀ := by
    dsimp only [z0,z1,z2,aperyMass]
    rw [show C₀-A-A=C₀-2*A by ring,hzT,sub_zero]
    ring
  linarith only [H₁,H₂,he,hz2,hbad]

/-- There cannot be a true selected step in the second gap. Its own
two-layer enlarged-window rows give 5/8 of that real step as an upper
bound, which is at most 1. -/
theorem lastCrossingThree_smallGap
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A b : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hz : ∀ t≤A,F t=0) (hA : 10/9≤A) (hbad : 1<F C₀)
    (hb0 : 3/2≤b) (hb1 : b≤8/5) :
    ¬JSP000299.SelectedLimit S r b := by
  intro hB
  obtain ⟨φ,x,hφ,hmem,hlim⟩ := hB
  have hφ' := hφ.tendsto_atTop
  have hq := JSP000299.certificate_trueAperyModulus_of_prefixLimit
    (RealizedPrefixLimit_on_subsequence p hφ) (n∘φ) x
    (show 0<b by linarith only [hb0])
    (hφ'.eventually hn) (fun d h => hφ'.eventually (hd d h)) hmem (hN.comp hφ') hlim
  have H₁ := JSP000299.apery_two_threshold_row F hq 2 1 (C:=C₀) (D:=C₀-b)
    (by norm_num) (by linarith only [hb1]) (by norm_num; linarith only [hb0])
  have H₂ := JSP000299.apery_two_threshold_row F hq 0 4 (C:=C₀) (D:=C₀-b)
    (by norm_num) (by linarith only [hb1]) (by norm_num; linarith only [hb0])
  have hz₂ : F (C₀-b-b)=0 := hz _ (by linarith only [hA,hb0])
  simp [aperyMass,hz₂] at H₁ H₂
  linarith only [H₁,H₂,hbad,hb1]

/-- Multiplying an actually selected point by a natural number and
adding fixed selected sequences works on the same subsequence. -/
theorem selectedLimit_affine_seq
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {x A B : ℝ}
    (h : JSP000299.SelectedLimit S r x) (a b : ℕ→ℕ)
    (ha : ∀ᶠ i in atTop,a i∈S i) (hb : ∀ᶠ i in atTop,b i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    (u v w : ℕ) :
    JSP000299.SelectedLimit S r ((u:ℝ)*x+(v:ℝ)*A+(w:ℝ)*B) := by
  obtain ⟨φ,y,hφ,hy,hlim⟩ := h
  let z (i : ℕ) := u*y i+v*a (φ i)+w*b (φ i)
  refine ⟨φ,z,hφ,?_,?_⟩
  · filter_upwards [hy,hφ.tendsto_atTop.eventually ha,hφ.tendsto_atTop.eventually hb] with i hi hj hk
    exact (S (φ i)).add_mem
      ((S (φ i)).add_mem ((S (φ i)).nsmul_mem hi u) ((S (φ i)).nsmul_mem hj v))
      ((S (φ i)).nsmul_mem hk w)
  · have H := ((hlim.const_mul (u:ℝ)).add ((hA.comp hφ.tendsto_atTop).const_mul (v:ℝ))).add
       ((hB.comp hφ.tendsto_atTop).const_mul (w:ℝ))
    simpa only [z,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,Function.comp_apply] using H

/-- Both true gaps transport to every affine preimage on a fixed profile. -/
theorem lastCrossingThree_affine_flat
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (a b : ℕ→ℕ) {A B : ℝ}
    (ha : ∀ᶠ i in atTop,a i∈S i) (hb : ∀ᶠ i in atTop,b i∈S i)
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hB : Tendsto (fun i => (b i:ℝ)/r i) atTop (𝓝 B))
    {U V : ℝ} (hGap : ∀ y, U≤y → y≤V → ¬JSP000299.SelectedLimit S r y)
    (u v w : ℕ) {L R : ℝ} (hL : 0≤L) (hLR : L≤R)
    (hLow : U≤(u:ℝ)*L+(v:ℝ)*A+(w:ℝ)*B)
    (hHigh : (u:ℝ)*R+(v:ℝ)*A+(w:ℝ)*B≤V) :
    F R=F L := by
  apply JSP000299.profile_constant_of_no_selected_open p hL hLR
  intro x hx hz hSel
  refine hGap _ (?_) (?_) (selectedLimit_affine_seq hSel a b ha hb hA hB u v w)
  · exact hLow.trans (by gcongr)
  · exact (show (u:ℝ)*x+(v:ℝ)*A+(w:ℝ)*B≤(u:ℝ)*R+(v:ℝ)*A+(w:ℝ)*B by gcongr).trans hHigh

end JSP000299.Certificates
