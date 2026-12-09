import JSP000299.S8.Base
import JSP000299.ShiftedFixedEndpointLimit
import JSP000299.SelectedSupport

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def gapD (A : ℝ) : ℝ := 135/28-3*A/2

/-- Scaled early mass required by all centered branches at 59/140. -/
theorem three_layer_early_mass
    (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hm : Monotone F) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hz : ∀ t≤A, F t=0) (hA0 : 17/14≤A) (hA1 : 3*A≤capR)
    (hA2 : capR≤4*A) (hbad : 1<F capR) :
    (A≤37/28 → 5/42<F (capR-2*A)) ∧
    (A≤37/28 → 2*A/5-27/70<F (capR-2*A)) ∧
    (37/28≤A → 6/5-4*A/5<F (capR-2*A)) := by
  let C := capR
  let R := aperyMass F A
  let x := R C
  let y := R (C-A)
  let z := R (C-2*A)
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have hz' : F (C-3*A)=0 := hz _ (by linarith only [hA2])
  have hz0 : z=F (C-2*A) := by
    dsimp only [z,R,aperyMass]
    rw [show C-2*A-A=C-3*A by ring,hz',sub_zero]
  have hs : x+y+z=F C := by
    dsimp only [x,y,R,aperyMass]
    rw [show C-A-A=C-2*A by ring,hz0]
    ring
  let t := targetR+A-2*C
  have ht0 : 0≤t := by dsimp only [t]; linarith only [hc,hn,hA0]
  have h3yz := apery_two_threshold_row F hT 3 1 (C:=C-A) (D:=C-2*A)
    (by linarith only [hA1,hA0]) (by linarith only [hA1,hA0])
    (by norm_num; linarith only [hA0,hc,hn])
  norm_num at h3yz
  change 3*y+z≤A at h3yz
  have h12 := apery_two_threshold_row F hT 1 2 (C:=C) (D:=C-A)
    (by rw [hc]; positivity) (by linarith only [hA1,hA0])
    (by norm_num; linarith only [hA0,hc,hn])
  norm_num at h12
  change x+2*y≤A at h12
  have h21 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=t)
    (by rw [hc]; positivity) ht0 (by norm_num; dsimp only [t]; ring_nf; rfl)
  norm_num at h21
  change 2*x+R t≤A at h21
  have Hlow (h : A≤37/28) : 2*x+y≤37/14-A := by
    have ht : t≤C-A := by dsimp only [t]; linarith only [h,hc,hn]
    have H := modulus_lip F A hm hu ht
    change y-R t≤C-A-t at H
    dsimp only [t] at H
    linarith only [H,h21,hc,hn]
  have Hhigh (h : 37/28≤A) : 2*x+y≤A := by
    have ht : C-A≤t := by dsimp only [t]; linarith only [h,hc,hn]
    have H := hT.monotone ht
    change y≤R t at H
    linarith only [H,h21]
  refine ⟨?_,?_,?_⟩
  · intro h
    change 1<F C at hbad
    rw [←hz0]
    linarith only [Hlow h,h12,hs,hbad]
  · intro h
    change 1<F C at hbad
    rw [←hz0]
    linarith only [Hlow h,h3yz,hs,hbad]
  · intro h
    change 1<F C at hbad
    rw [←hz0]
    linarith only [Hhigh h,h3yz,hs,hbad]

/-- The clipped three-fold budget also allows repeated residue points:
they first occur above A+b, so their full physical width is charged. -/
theorem three_fold_selected_score
    (F : ℝ→ℝ) (A b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hz : ∀ t≤A, F t=0) (hbD : gapD A≤b) (hb3 : b≤3) :
    F capR≤1 := by
  let C := capR
  let N := targetR
  let e := min C ((N+b)/3)
  have hc : C=59/14 := rfl
  have hn : N=10 := rfl
  have hd : gapD A=135/28-3*A/2 := rfl
  have hb := hT.positive
  have he0 : 0≤e := le_min (by rw [hc]; positivity) (by rw [hn]; positivity)
  have heb : 3*e≤N+b := by
    have h : e≤(N+b)/3 := min_le_right _ _
    linarith only [h]
  have heC : e≤C := min_le_left _ _
  have HR := apery_replicate_bound F hT 3 he0 (by norm_num; exact heb)
  norm_num [aperyMass] at HR
  have hdiff := hu e C heC
  by_cases hrep : e-b≤A
  · rw [hz (e-b) hrep,sub_zero] at HR
    by_cases h : C≤(N+b)/3
    · have he : e=C := min_eq_left h
      rw [he] at HR
      change F C≤1
      linarith only [HR,hb3]
    · have he : e=(N+b)/3 := min_eq_right (le_of_not_ge h)
      rw [he] at HR hdiff
      change F C≤1
      linarith only [HR,hdiff,hc,hn]
  · have hrep' := hu A (e-b) (le_of_not_ge hrep)
    rw [hz A le_rfl,sub_zero] at hrep'
    change F C≤1
    linarith only [HR,hrep',hdiff,hc,hd,hbD]

theorem no_selected_gapD
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hz : ∀ t≤A, F t=0) (hA : 3*A≤capR) (hbad : 1<F capR) :
    ∀ b, gapD A≤b → b≤3 → ¬SelectedLimit S r b := by
  intro b hbD hb3
  have hc : capR=59/14 := rfl
  have hd : gapD A=135/28-3*A/2 := rfl
  obtain ⟨_,_,hu⟩ := realized_standard_prefix_bounds p
  apply no_selected_of_modulus_score p n hn hdiv hN hbad
    (show 0<b by linarith only [hA,hc,hd,hbD])
  intro hT
  exact three_fold_selected_score F A b hT hu hz hbD hb3

theorem two_layer_selected_mass
    (F : ℝ→ℝ) (A b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hTa : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hA0 : 17/14≤A) (hb0 : 3/2≤b) (hb1 : b≤capR)
    (hfit : capR≤A+2*b) :
    F capR≤b/2+A/8+F (capR-b-A)/2 := by
  let C := capR
  let t := C-b
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have ht : 0≤t := by dsimp only [t]; linarith only [hb1]
  have h1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=t)
    (by rw [hc]; positivity) ht (by norm_num; dsimp only [t]; linarith only [hc,hn,hb0])
  have h4 := apery_replicate_bound F hTa 4 ht
    (by norm_num; dsimp only [t]; linarith only [hc,hn,hb0,hA0])
  norm_num [aperyMass] at h1 h4
  change 2*(F C-F (C-b))+(F t-F (t-b))≤b at h1
  change 4*(F t-F (t-A))≤A at h4
  rw [hz (t-b) (by dsimp only [t]; linarith only [hfit])] at h1
  dsimp only [t] at h1 h4
  exact (by change F C≤b/2+A/8+F (C-b-A)/2; linarith only [h1,h4])

theorem no_selected_high_early
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hTa : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hA : 62/49≤A) (hbad : 1<F capR) :
    ∀ b, 3/2≤b → b≤capR-2*A → ¬SelectedLimit S r b := by
  intro b hb0 hb1
  have hc : capR=59/14 := rfl
  obtain ⟨_,_,hu⟩ := realized_standard_prefix_bounds p
  apply no_selected_of_modulus_score p n hn hdiv hN hbad
    (show 0<b by linarith only [hb0])
  intro hT
  have h := two_layer_selected_mass F A b hT hTa hz
    (by linarith only [hA]) hb0 (by linarith only [hb1,hA])
    (by linarith only [hb0,hA,hc])
  have H := hu A (capR-b-A) (by linarith only [hb1])
  rw [hz A le_rfl,sub_zero] at H
  linarith only [h,H,hA,hc]

/-- The second true selected gap used to trim the middle box domain.
The shift in the endpoint step is three copies of the same genuine modulus. -/
theorem no_selected_middle_early
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop, n i∉S i)
    (hdiv : ∀d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hTa : TrueAperyModulus F targetR A) (hz : ∀ t≤A, F t=0)
    (hA0 : 17/14≤A) (hA1 : A≤62/49) (hbad : 1<F capR) :
    ∀ b, 3/2≤b → b≤A+8/21 → ¬SelectedLimit S r b := by
  intro b hb0 hb1 H
  obtain ⟨φ,x,hφ,hx,hX⟩ := H
  have hc : capR=59/14 := rfl
  have hn0 : targetR=10 := rfl
  have Hφ := hφ.tendsto_atTop
  have p' := RealizedPrefixLimit_on_subsequence p hφ
  have htrue := certificate_trueAperyModulus_of_prefixLimit p' (n ∘ φ) x
    (show 0<b by linarith only [hb0]) (Hφ.eventually hn)
    (fun d hd' => Hφ.eventually (hdiv d hd')) hx (hN.comp Hφ) hX
  have hm := two_layer_selected_mass F A b htrue hTa hz hA0 hb0
    (by linarith only [hc,hb1,hA1]) (by linarith only [hc,hA0,hb0])
  let y (i : ℕ) := 3*x i
  have hy : ∀ᶠ i in atTop, y i∈S (φ i) :=
    hx.mono (fun i hp => show 3*x i∈S (φ i) by
      have H := (S (φ i)).add_mem ((S (φ i)).add_mem hp hp) hp
      convert H using 1
      omega)
  have hY : Tendsto (fun i => (y i:ℝ)/r (φ i)) atTop (𝓝 (3*b)) := by
    simpa only [y,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hX.const_mul (3:ℝ)
  have h := repeated_shifted_fixedWindow_endpoint_bound p' (n ∘ φ) y 4 (by decide)
    (U:=A) (V:=capR-b-A) (by linarith only [hA0]) (by linarith only [hA1,hb1,hc])
    (Hφ.eventually hn) hy (hN.comp Hφ) hY
  norm_num at h
  rw [hz A le_rfl,sub_zero] at h
  rcases h with h|h
  · linarith only [h,hm,hbad,hc,hn0,hb1,hA0]
  · linarith only [h,hm,hbad,hc,hn0,hb1]

end JSP000299.S8
