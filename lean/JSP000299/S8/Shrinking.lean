import JSP000299.S8.SmallMultiplicity
import Mathlib.Algebra.BigOperators.Intervals

open Filter Topology
open scoped Classical
namespace JSP000299
open Certificates

private theorem closedPrefix_last_layers (S : AddSubmonoid ℕ) {a E : ℕ}
    (ha0 : 0<a) (ha : a∈S) (L : ℕ) (hL : L*a≤E) :
    (closedPrefix S E).card = (closedPrefix S (E-L*a)).card+
      ∑ i ∈ Finset.range L,(aperyPrefix S a (E-i*a)).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul] at hL
    have HS := closedPrefix_card_split S ha0 ha (show a≤E-L*a by omega)
    rw [Finset.sum_range_succ,ih (by omega),HS,Nat.succ_mul,Nat.sub_sub]
    omega

private theorem fixedDivisibility (n : ℕ→ℕ)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ d : ℕ,0<d→d≤K→d∣n i := by
  induction K with
  | zero => exact Eventually.of_forall (by intro _ _ _ _; omega)
  | succ K ih =>
    filter_upwards [ih,hd (K+1) (by omega)] with i h h'
    intro d hd0 hd1
    by_cases hk : d≤K
    · exact h d hd0 hk
    · rwa [show d=K+1 by omega]

/-- The finite four-coordinate reflected average for a shifted ordinary
Apéry window. Valid even when the number of participating layers grows. -/
theorem balanced_finite_four_window (S : AddSubmonoid ℕ) {a E n K m : ℕ}
    (ha0 : 0<a) (ha : a∈S) (hm : 1≤m) (hE : m*a≤E) (hn : n∉S)
    (hbud : 2*E+2*(E-m*a)+a<n) (hd : ∀ d : ℕ,0<d→d≤K→d∣n) :
    (closedPrefix S E).card ≤ (closedPrefix S (E-m*a)).card+
      (m:ℝ)*a/4+(E:ℝ)/((K:ℝ)+1) := by
  letI : NeZero a := ⟨ha0.ne'⟩
  let W (i : ℕ) := (aperyPrefix S a (E-i*a)).card
  have hrow (i : ℕ) (hi : i∈Finset.range m) :
      2*(W i:ℝ)+2*(W (m-1-i):ℝ)≤(a:ℝ)+2*((a/(K+1):ℕ):ℝ) := by
    have hi' := Finset.mem_range.mp hi
    let j := m-1-i
    have hji : i+j=m-1 := by dsimp only [j]; omega
    have hí := (Nat.mul_le_mul_right a (show i≤m by omega)).trans hE
    have hj := (Nat.mul_le_mul_right a (show j≤m by omega)).trans hE
    have H1 := Nat.sub_add_cancel hí
    have H2 := Nat.sub_add_cancel hj
    have H3 : i*a+j*a+a=m*a := by
      calc
        i*a+j*a+a=(i+j+1)*a := by simp [Nat.add_mul]
        _=m*a := by rw [hji,show m-1+1=m by omega]
    let xs := [E-i*a,E-i*a,E-j*a,E-j*a]
    have hs : xs.sum<n+a := by
      dsimp only [xs,List.sum_cons,List.sum_nil]
      omega
    have H := apery_row_cardinality_bound S n K xs ha hn hs (by norm_num [xs]) hd
    simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil,show 4-2=(2:ℕ) by decide] at H
    have H' : 2*W i+2*W j≤a+2*(a/(K+1)) := by dsimp only [W]; omega
    exact_mod_cast H'
  have hr := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hr
  rw [Finset.sum_range_reflect (fun x => (W x:ℝ)) m] at hr
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hr
  have hfloor : ((a/(K+1):ℕ):ℝ)≤(a:ℝ)/((K:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self a (K+1)
  have hs₁ := mul_le_mul_of_nonneg_left hfloor (show 0≤2*(m:ℝ) by positivity)
  have hs₂ : (m:ℝ)*a≤(E:ℝ) := by exact_mod_cast hE
  have hs₃ := div_le_div_of_nonneg_right hs₂ (show 0≤(K:ℝ)+1 by positivity)
  have hs₄ : (m:ℝ)*a/((K:ℝ)+1)=(m:ℝ)*((a:ℝ)/((K:ℝ)+1)) := by ring
  have hm' := closedPrefix_last_layers S ha0 ha m hE
  rw [hm',Nat.cast_add,Nat.cast_sum]
  change _+(∑ i ∈ Finset.range m,(W i:ℝ))≤_
  rw [mul_add,mul_left_comm (m:ℝ) 2] at hr
  have HE : (2*(m:ℝ))*((a:ℝ)/((K:ℝ)+1))=2*((m:ℝ)*((a:ℝ)/((K:ℝ)+1))) := by ring
  rw [HE,←hs₄] at hs₁
  linarith only [hr,hs₁,hs₃,show 0≤(E:ℝ)/((K:ℝ)+1) by positivity]

/-- Four reflected physical coordinates at any fixed shifted cap when
the actual least selected element shrinks to zero after normalization. -/
theorem shrinking_multiplicity_fourWindow
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) {C D N : ℝ}
    (hD : 0≤D) (hDC : D<C) (hWin : 2*(C+D)<N)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 0)) : F C-F D≤(C-D)/4 := by
  let E (i : ℕ) := ⌊C*r i⌋₊
  let cut (i : ℕ) := ⌊D*r i⌋₊
  let m (i : ℕ) := (E i-cut i)/a i
  let e (i : ℕ) := E i-m i*a i
  have hE := tendsto_floor_mul_div r p.scaleTop C (hD.trans hDC.le)
  have hcut := tendsto_floor_mul_div r p.scaleTop D hD
  have hr := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hCutLE : ∀ᶠ i in atTop,cut i≤E i := by
    filter_upwards [hcut.eventually_lt hE hDC,hr] with i h hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hi).mp h).le
  have hm : ∀ᶠ i in atTop, m i*a i≤E i := Eventually.of_forall (fun i =>
    (Nat.div_mul_le_self (E i-cut i) (a i)).trans (Nat.sub_le ..))
  have hmlim : ∀ᶠ i in atTop,1≤m i := by
    have H := hcut.add hA
    rw [add_zero] at H
    filter_upwards [H.eventually_lt hE hDC,hr,ha] with i hh hi hai
    have hh' : ((cut i:ℝ)+(a i:ℝ))/r i<(E i:ℝ)/r i := by simpa only [add_div] using hh
    have hI : cut i+a i<E i := by exact_mod_cast (div_lt_div_iff_of_pos_right hi).mp hh'
    exact (Nat.le_div_iff_mul_le hai.1).mpr (by simp only [one_mul]; omega)
  have hsand : ∀ᶠ i in atTop, cut i≤e i ∧ e i≤cut i+a i := by
    filter_upwards [hCutLE,ha] with i hc hi
    have h1 : m i*a i≤E i-cut i := Nat.div_mul_le_self _ _
    have h2 := Nat.mod_add_div (E i-cut i) (a i)
    have h3 := Nat.mod_lt (E i-cut i) hi.1
    change (E i-cut i)%a i+a i*((E i-cut i)/a i)=E i-cut i at h2
    rw [Nat.mul_comm (a i),show (E i-cut i)/a i=m i by rfl] at h2
    dsimp only [e]
    omega
  have he : Tendsto (fun i => (e i:ℝ)/r i) atTop (𝓝 D) := by
    have H := hcut.add hA
    rw [add_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hcut H
    · filter_upwards [hsand,hr] with i hi hri
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi.1) hri.le
    · filter_upwards [hsand,hr] with i hi hri
      have H := div_le_div_of_nonneg_right (by exact_mod_cast hi.2 :
        (e i:ℝ)≤(cut i:ℝ)+(a i:ℝ)) hri.le
      simpa only [add_div] using H
  have hb : ∀ᶠ i in atTop,2*E i+2*(E i-m i*a i)+a i<n i := by
    have H := ((hE.const_mul 2).add (he.const_mul 2)).add hA
    rw [add_zero] at H
    filter_upwards [H.eventually_lt hN (by linarith only [hWin]),hr] with i hi hri
    have hh : (2*(E i:ℝ)+2*(e i:ℝ)+(a i:ℝ))/r i<(n i:ℝ)/r i := by
      simpa only [add_div,mul_div_assoc] using hi
    exact_mod_cast (div_lt_div_iff_of_pos_right hri).mp hh
  have hlim := (p.moving E C hE).sub (p.moving e D he)
  have hfinite (K : ℕ) : F C-F D≤(C-D)/4+C/((K:ℝ)+1) := by
    apply le_of_tendsto_of_tendsto hlim
      (((hE.sub he).div_const 4).add (hE.div_const ((K:ℝ)+1)))
    filter_upwards [hm,hmlim,hb,hn,hr,ha,fixedDivisibility n hd K] with i H Hm Hb Hn Hr Ha Hd
    have HH := balanced_finite_four_window (S i) Ha.1 Ha.2 Hm H Hn Hb Hd
    have HH' : ((closedPrefix (S i) (E i)).card:ℝ)-((closedPrefix (S i) (e i)).card:ℝ)≤
        ((E i:ℝ)-(e i:ℝ))/4+(E i:ℝ)/((K:ℝ)+1) := by
      have He : (m i:ℝ)*(a i:ℝ)=(E i:ℝ)-(e i:ℝ) := by
        dsimp only [e]
        rw [Nat.cast_sub H,Nat.cast_mul]
        ring
      change _≤((closedPrefix (S i) (e i)).card:ℝ)+(m i:ℝ)*(a i:ℝ)/4+_ at HH
      linarith only [HH,He]
    have Hd' := div_le_div_of_nonneg_right HH' Hr.le
    simpa only [Pi.sub_apply,Pi.add_apply,sub_div,add_div,
      show ∀ x y z : ℝ,x/y/z=x/z/y from fun _ _ _ => by ring] using Hd'
  have hbot : Tendsto (fun K : ℕ => C/((K:ℝ)+1)) atTop (𝓝 0) := by
    have H : Tendsto (fun K : ℕ => (K:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp H).const_mul C
  have htop := (tendsto_const_nhds (x:=(C-D)/4)).add hbot
  rw [add_zero] at htop
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htop (Eventually.of_forall hfinite)

namespace S8

theorem shrinking_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 0)) : F capR≤1 := by
  have H := shrinking_multiplicity_fourWindow p n a (C:=capR) (D:=39/50)
    (by norm_num) (by norm_num [capR]) (by norm_num [capR,targetR]) hn hd
    (ha.mono (fun _ H=>⟨H.1,H.2.1⟩)) hN hA
  have H' := shrinking_multiplicity_profile_bound p n a 24 (by decide) (C:=39/50)
    (by norm_num) (by norm_num [targetR]) hA hN hn hd ha
  linarith only [H,H',show capR=59/14 from rfl]

end S8
end JSP000299
