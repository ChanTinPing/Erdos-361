import JSP000299.S8.Base
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def twoGap (A : ℝ) : ℝ := (targetR-3*A)/2

theorem twoGap_excluded
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hz : ∀ t≤A,F t=0) (hbad : 1<F capR) :
    ∀ b, 0<b → twoGap A≤b → b≤3 → ¬SelectedLimit S r b := by
  intro b hb hG hb'
  have hu := (realized_standard_prefix_bounds p).2.2
  have hg : twoGap A=(targetR-3*A)/2 := rfl
  exact no_selectedLimit_of_adjustable_cap_test p n 3 (by decide)
    (by norm_num [targetR]) (by norm_num [capR]) (by norm_num [capR,targetR])
    hn hd hN hz hu hbad hb (by exact hb') (by norm_num; linarith only [hg,hG])

theorem oneLayer_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hz : ∀ t≤A,F t=0) (hh : capR≤2*A) : F capR≤1 := by
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have hA2 : 2<A := by linarith only [hh,hc]
  have hA0 : 0<A := by linarith only [hA2]
  by_contra! hbad
  by_cases hA3 : A≤3
  · have hg : twoGap A≤A := by unfold twoGap; linarith only [hA2,hnR]
    exact twoGap_excluded p n A hn hd hN hz hbad A hA0 hg hA3
      (SelectedLimit_of_tendsto a ha hA)
  · by_cases hCA : capR≤A
    · have H := hz _ hCA
      linarith only [H,hbad]
    · have H := repeated_fixedWindow_endpoint_bound p n 3 (by decide) (U:=A) (V:=capR)
        hA0 (lt_of_not_ge hCA).le hn hN
      rw [hz A le_rfl,sub_zero] at H
      change 3*F capR≤ max (targetR-3*A) (3*capR-targetR) at H
      have H' : max (targetR-3*A) (3*capR-targetR)≤3 := by
        apply max_le <;> linarith only [hc,hnR,lt_of_not_ge hA3]
      linarith only [H.trans H',hbad]

theorem two_upper_first (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hA0 : capR≤3*A) (hA1 : 2*A≤capR) (hz : ∀ t≤A,F t=0) :
    F capR≤A/2+F (capR-A)/2 := by
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have H := apery_two_threshold_row F hT 2 1 (C:=capR) (D:=capR-A)
    (by norm_num [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hnR,hA0])
  norm_num at H
  unfold aperyMass at H
  have Hzero : F (capR-2*A)=0 := hz _ (by linarith only [hA0])
  rw [show capR-A-A=capR-2*A by ring,Hzero,sub_zero] at H
  linarith only [H]

theorem two_small_score (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hA0 : capR≤3*A) (hA1 : 2*A≤capR) (hA2 : A≤8/5) (hz : ∀ t≤A,F t=0) :
    F capR≤1 := by
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have H := two_upper_first F A hT hA0 hA1 hz
  have H' := apery_two_threshold_row F hT 0 4 (C:=capR) (D:=capR-A)
    (by norm_num [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hnR,hA0])
  norm_num at H'
  unfold aperyMass at H'
  have Hzero : F (capR-2*A)=0 := hz _ (by linarith only [hA0])
  rw [show capR-A-A=capR-2*A by ring,Hzero,sub_zero] at H'
  linarith only [H,H',hA2]

end JSP000299.S8
