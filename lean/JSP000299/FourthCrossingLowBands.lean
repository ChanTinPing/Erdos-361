import JSP000299.FourthCrossingRows
import JSP000299.FourthCrossingVirtualTable
import JSP000299.LayerRowDualPartial
import JSP000299.SmallCrossingExceptions67
import JSP000299.AdjustableGapLimit

open Filter Topology
namespace JSP000299.FourthCrossing
open Certificates

/-- The one-sided Lipschitz bound on the increment profile of any true
modulus follows from the physical prefix slope and monotonicity. -/
theorem modulus_lip (F : ℝ→ℝ) (b : ℝ) (hm : Monotone F)
    (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s) {s t : ℝ} (hst : s≤t) :
    aperyMass F b t-aperyMass F b s≤t-s := by
  unfold aperyMass
  linarith only [hu s t hst,hm (sub_le_sub_right hst b)]

theorem no_selected_of_modulus_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) {N cap b : ℝ} (hn : ∀ᶠ i in atTop, n i∉S i)
    (hd : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hbad : 1<F cap) (hb : 0<b)
    (hscore : TrueAperyModulus F N b → F cap≤1) : ¬SelectedLimit S r b := by
  rintro ⟨φ,x,hφ,hx,ht⟩
  have Hφ := hφ.tendsto_atTop
  have htrue := certificate_trueAperyModulus_of_prefixLimit
    (RealizedPrefixLimit_on_subsequence p hφ) (n ∘ φ) x hb
    (Hφ.eventually hn) (fun d hd' => Hφ.eventually (hd d hd')) hx (hN.comp Hφ) ht
  exact not_lt_of_ge (hscore htrue) hbad

theorem partial_dual {m L : ℕ} (d : NaturalLayerDual m L) (hd : d.Valid targetQ capQ)
    (F : ℝ→ℝ) (b : ℝ) (hT : TrueAperyModulus F targetR b)
    (hwin : ((L:ℝ)-1)*b≤capR) (hb₀ : (d.low:ℝ)≤b) (hb₁ : b≤(d.high:ℝ)) :
    F capR-F (capR-(L:ℝ)*b)≤1 := by
  have hN : (targetQ:ℝ)=targetR := by norm_num [targetQ,targetR]
  have hc : (capQ:ℝ)=capR := by norm_num [capQ,capR]
  rw [←hN] at hT
  rw [←hc] at hwin ⊢
  exact d.sound_partial targetQ capQ hd F b hT hwin hb₀ hb₁

/-- The first two Apéry layers are cheap at a range of genuine moduli;
this does not need the least positive element to equal the modulus. -/
theorem low_two_mass (F : ℝ→ℝ) (b : ℝ) (ht : TrueAperyModulus F targetR b)
    (hb0 : 32/25≤b) (hb1 : b≤capR) :
    aperyMass F b capR+aperyMass F b (capR-b)≤5*b/8 := by
  have hc : capR=23/5 := rfl
  have hn : targetR=12 := rfl
  have H1 := apery_two_threshold_row F ht 2 1 (C:=capR) (D:=capR-b)
    (by norm_num [hc]) (by linarith only [hb1]) (by norm_num; linarith only [hc,hn,hb0])
  have H2 := apery_two_threshold_row F ht 0 4 (C:=capR) (D:=capR-b)
    (by norm_num [hc]) (by linarith only [hb1]) (by norm_num; linarith only [hc,hn,hb0])
  norm_num at H1 H2
  linarith only [H1,H2]

/-- Any actual modulus in the low two-layer score range closes the cap
if the true physical tail vanishes below the capped third window. -/
theorem low_two_score (F : ℝ→ℝ) (b : ℝ) (ht : TrueAperyModulus F targetR b)
    (hm : Monotone F) (hu : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hb0 : 32/25≤b) (hb1 : b≤9/5) (hzero : F (capR-2*b)=0) : F capR≤1 := by
  let C := capR
  let N := targetR
  let R := aperyMass F b
  let x := R C
  let y := R (C-b)
  have hc : C=23/5 := rfl
  have hn : N=12 := rfl
  have hmass : F C=x+y := by
    dsimp only [x,y,R,aperyMass]
    rw [show C-b-b=capR-2*b by dsimp only [C]; ring,hzero]
    ring
  by_cases h8 : b≤8/5
  · have H := low_two_mass F b ht hb0 (by linarith only [hc,hb1])
    change x+y≤5*b/8 at H
    change F C≤1
    linarith only [H,hmass,h8]
  have hb8 : 8/5≤b := le_of_not_ge h8
  let s := N+b-2*C
  have hs0 : 0≤s := by dsimp only [s]; linarith only [hc,hn,hb8]
  have hsC : s≤C := by dsimp only [s]; linarith only [hc,hn,hb1]
  have H1 := apery_two_threshold_row F ht 2 1 (C:=C) (D:=s)
    (by norm_num [hc]) hs0 (by norm_num; dsimp only [s]; linarith)
  have H2 := apery_two_threshold_row F ht 1 3 (C:=C) (D:=C-b)
    (by norm_num [hc]) (by linarith only [hc,hb1]) (by norm_num; linarith only [hc,hn,hb8])
  norm_num at H1 H2
  change 2*x+R s≤b at H1
  change x+3*y≤b at H2
  have HG := modulus_lip F b hm hu hsC
  change x-R s≤C-s at HG
  dsimp only [s] at HG
  change F C≤1
  linarith only [H1,H2,HG,hc,hn,hb1,hmass]

theorem one_score (F : ℝ→ℝ) (a : ℝ) (ht : TrueAperyModulus F targetR a)
    (hhalf : capR≤2*a) (h3 : a≤3) (hzero : ∀ t≤a, F t=0) : F capR≤1 := by
  have H := apery_two_threshold_row F ht 3 0 (C:=capR) (D:=capR)
    (by norm_num [capR]) (by norm_num [capR]) (by norm_num [capR,targetR]; norm_num [capR] at hhalf; linarith)
  norm_num at H
  unfold aperyMass at H
  have hz : F (capR-a)=0 := hzero _ (by linarith only [hhalf])
  rw [hz,sub_zero] at H
  linarith only [H,h3]

end JSP000299.FourthCrossing
