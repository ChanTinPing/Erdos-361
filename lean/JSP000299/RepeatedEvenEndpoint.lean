import JSP000299.RepeatedEndpointLimit

open Filter Topology
open scoped Classical

namespace JSP000299

/-- The pullback by doubling is a genuine additive semigroup. -/
def evenHalfSemigroup (S : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {x | 2*x∈S}
  zero_mem' := by simpa using S.zero_mem
  add_mem' := by
    intro x y hx hy
    change 2*(x+y)∈S
    rw [mul_add]
    exact S.add_mem hx hy

private theorem evenHalf_avoids {S : AddSubmonoid ℕ} {n : ℕ} (h : 2∣n) (hn : n∉S) :
    n/2∉evenHalfSemigroup S := by
  change 2*(n/2)∉S
  rwa [Nat.mul_div_cancel' h]

private theorem evenHalf_card {S : AddSubmonoid ℕ} {u v : ℕ}
    (hEven : ∀ x, 2*u≤x → x≤2*v → x∈S → 2∣x) :
    (((Finset.Icc (2*u) (2*v)).filter (·∈S)).card) =
      (((Finset.Icc u v).filter (·∈evenHalfSemigroup S)).card) := by
  let P := (Finset.Icc (2*u) (2*v)).filter (·∈S)
  let Q := (Finset.Icc u v).filter (·∈evenHalfSemigroup S)
  have heq : Q.image (fun x : ℕ => 2*x)=P := by
    ext x
    simp only [Q,P,Finset.mem_image,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨y,⟨⟨hl,hr⟩,H⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,H⟩
    · rintro ⟨⟨hl,hr⟩,H⟩
      have Hdiv : 2*(x/2)=x := Nat.mul_div_cancel' (hEven x hl hr H)
      refine ⟨x/2,⟨⟨by omega,by omega⟩,?_⟩,Hdiv⟩
      change 2*(x/2)∈S
      rwa [Hdiv]
  calc
    P.card = (Q.image (fun x : ℕ => 2*x)).card := by rw [heq]
    _ = Q.card := Finset.card_image_of_injective _ (by intro x y he; change 2*x=2*y at he; omega)

/-- Physical endpoint bound for an all-even moving window and an
eventually even forbidden target; the density is paid at half weight. -/
theorem repeated_even_endpoint_bound
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (u v n : ℕ → ℕ) (k : ℕ) (hk : 2≤k)
    {U V N : ℝ}
    (hulo : ∀ᶠ i in atTop, 0<u i) (huv : ∀ᶠ i in atTop, u i≤v i)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hnEven : ∀ᶠ i in atTop, 2∣n i)
    (hEven : ∀ᶠ i in atTop, ∀ x, 2*u i≤x→x≤2*v i→x∈S i→2∣x)
    (hU : Tendsto (fun i => ((u i:ℕ):ℝ)/scale i) atTop (𝓝 (U/2)))
    (hV : Tendsto (fun i => ((v i:ℕ):ℝ)/scale i) atTop (𝓝 (V/2)))
    (hN : Tendsto (fun i => ((n i:ℕ):ℝ)/scale i) atTop (𝓝 N)) :
    (k:ℝ)*(F V-F U)≤max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2 := by
  have hn2 : Tendsto (fun i => ((n i/2 : ℕ):ℝ)/scale i) atTop (𝓝 (N/2)) := by
    apply (hN.div_const 2).congr'
    filter_upwards [hnEven] with i hni
    have H : 2*((n i/2:ℕ):ℝ)=(n i:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hni
    rw [←H]
    ring
  have HU : Tendsto (fun i => ((2*u i:ℕ):ℝ)/scale i) atTop (𝓝 U) := by
    have H := hU.const_mul 2
    rw [show 2*(U/2)=U by ring] at H
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using H
  have HV : Tendsto (fun i => ((2*v i:ℕ):ℝ)/scale i) atTop (𝓝 V) := by
    have H := hV.const_mul 2
    rw [show 2*(V/2)=V by ring] at H
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using H
  have Pmass := tendsto_semigroup_closedWindow_of_prefixLimit p (fun i => 2*u i) (fun i => 2*v i)
    (hulo.mono (fun _ hi => by omega)) (huv.mono (fun _ hi => by omega)) HU HV
  let Q (i : ℕ) := (Finset.Icc (u i) (v i)).filter (·∈evenHalfSemigroup (S i))
  have Qmass : Tendsto (fun i => ((Q i).card:ℝ)/scale i) atTop (𝓝 (F V-F U)) := by
    apply Pmass.congr'
    filter_upwards [hEven] with i hi
    rw [evenHalf_card hi]
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have HL := hn2.sub (hU.const_mul (k:ℝ))
  have HR := (hV.const_mul (k:ℝ)).sub hn2
  have H := (HL.max HR).add (hinv.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at H
  have Hbound : (k:ℝ)*(F V-F U)≤max (N/2-(k:ℝ)*(U/2)) ((k:ℝ)*(V/2)-N/2) := by
    apply le_of_tendsto_of_tendsto (Qmass.const_mul (k:ℝ)) H
    filter_upwards [huv,hn,hnEven,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))]
      with i hi hni hei hp
    have h := repeated_endpoint_bound (evenHalfSemigroup (S i)) (Q i) hi
      (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)
      (show 0∈evenHalfSemigroup (S i) from (evenHalfSemigroup (S i)).zero_mem)
      (evenHalf_avoids hei hni) hk
    have hall :
        ((Q i).card : ℝ)*(k:ℝ) ≤
          max (((n i/2:ℕ):ℝ)-(k:ℝ)*(u i:ℝ)) ((k:ℝ)*(v i:ℝ)-((n i/2:ℕ):ℝ))+(k:ℝ) := by
      have HH := Int.cast_mono (R:=ℝ) h
      simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_max,Int.cast_zero,Nat.cast_zero,sub_zero] using HH
    have HD := div_le_div_of_nonneg_right hall hp.le
    change (k:ℝ)*((Q i).card/scale i)≤
      max (((n i/2:ℕ):ℝ)/scale i-(k:ℝ)*((u i:ℝ)/scale i))
        ((k:ℝ)*((v i:ℝ)/scale i)-((n i/2:ℕ):ℝ)/scale i)+(k:ℝ)*(1/scale i)
    rw [add_div, (by
      rcases le_total (((n i/2:ℕ):ℝ)-(k:ℝ)*(u i:ℝ)) ((k:ℝ)*(v i:ℝ)-((n i/2:ℕ):ℝ)) with hz|hz
      · rw [max_eq_right hz,max_eq_right (div_le_div_of_nonneg_right hz hp.le)]
      · rw [max_eq_left hz,max_eq_left (div_le_div_of_nonneg_right hz hp.le)] :
      max (((n i/2:ℕ):ℝ)-(k:ℝ)*(u i:ℝ)) ((k:ℝ)*(v i:ℝ)-((n i/2:ℕ):ℝ))/scale i =
        max ((((n i/2:ℕ):ℝ)-(k:ℝ)*(u i:ℝ))/scale i)
          (((k:ℝ)*(v i:ℝ)-((n i/2:ℕ):ℝ))/scale i))] at HD
    simpa only [sub_div,mul_div_assoc,mul_comm ((Q i).card:ℝ) (k:ℝ),mul_one_div] using HD
  have hl : N/2-(k:ℝ)*(U/2)=(N-(k:ℝ)*U)/2 := by ring
  have hr : (k:ℝ)*(V/2)-N/2=((k:ℝ)*V-N)/2 := by ring
  rw [hl,hr] at Hbound
  rcases le_total (N-(k:ℝ)*U) ((k:ℝ)*V-N) with h|h
  · rw [max_eq_right h]
    simpa only [max_eq_right (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))] using Hbound
  · rw [max_eq_left h]
    simpa only [max_eq_left (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))] using Hbound

end JSP000299
