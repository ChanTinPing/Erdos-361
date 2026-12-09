import JSP000299.RepeatedExactFoldEndpoint
import JSP000299.SemigroupWindowLimit
import Mathlib.Tactic.FieldSimp

open Filter Topology
open scoped Classical
namespace JSP000299

/-- Selected integers in a specified parity class of an actual window. -/
noncomputable def paritySelectedWindow (S : AddSubmonoid ℕ) (u v r : ℕ) : Finset ℕ :=
  (Finset.Icc u v).filter (fun x => x∈S ∧ x%2=r)

private theorem halve_card {S : AddSubmonoid ℕ} (u v r : ℕ) :
    ((paritySelectedWindow S u v r).image (fun x => x/2)).card =
      (paritySelectedWindow S u v r).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have h₁ := (Finset.mem_filter.mp hx).2.2
  have h₂ := (Finset.mem_filter.mp hy).2.2
  change x/2=y/2 at h
  omega

private theorem halve_subset {S : AddSubmonoid ℕ} (u v r : ℕ) :
    (paritySelectedWindow S u v r).image (fun x => x/2) ⊆ Finset.Icc (u/2) (v/2) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
  exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right h.1,Nat.div_le_div_right h.2⟩

/-- Halving an integer window endpoint introduces only an o(scale) seam. -/
theorem tendsto_half_nat_normalized {z : ℕ→ℕ} {scale : ℕ→ℝ} {Z : ℝ}
    (h : Tendsto (fun i => (z i:ℝ)/scale i) atTop (𝓝 Z)) (hs : Tendsto scale atTop atTop) :
    Tendsto (fun i => ((z i/2:ℕ):ℝ)/scale i) atTop (𝓝 (Z/2)) := by
  have hi : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hδ := (h.div_const 2).sub hi
  rw [sub_zero] at hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hδ (h.div_const 2)
  · filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    have hNat : z i≤2*(z i/2)+2 := by omega
    have hR : (z i:ℝ)≤2*((z i/2:ℕ):ℝ)+2 := by exact_mod_cast hNat
    have hd := div_le_div_of_nonneg_right hR hi.le
    rw [add_div,mul_div_assoc] at hd
    change (z i:ℝ)/scale i/2-1/scale i≤((z i/2:ℕ):ℝ)/scale i
    linarith only [hd,show 2/scale i=2*(1/scale i) by ring]
  · filter_upwards [hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    have hNat : 2*(z i/2)≤z i := by omega
    have hR : 2*((z i/2:ℕ):ℝ)≤(z i:ℝ) := by exact_mod_cast hNat
    have hd := div_le_div_of_nonneg_right hR hi.le
    rw [mul_div_assoc] at hd
    change ((z i/2:ℕ):ℝ)/scale i≤(z i:ℝ)/scale i/2
    linarith only [hd]

/-- Physical density bound for one parity class, including the odd
translate. Only the prescribed even fold must avoid the shifted target. -/
theorem eventually_paritySelectedWindow_endpoint_of_mul_even
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (u v n : ℕ→ℕ) (r k : ℕ)
    (hk : 2≤k) (hkEven : 2∣k*r) {U V N : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hU : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 V))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (huv : ∀ᶠ i in atTop, u i≤v i)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hne : ∀ᶠ i in atTop, 2∣n i)
    (hkr : ∀ᶠ i in atTop, k*r≤n i) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in atTop, (k:ℝ)*(((paritySelectedWindow (S i) (u i) (v i) r).card:ℝ)/scale i) ≤
      max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2+ε := by
  let z (i : ℕ) := (n i-k*r)/2
  have hAff : ∀ᶠ i in atTop, n i=k*r+2*z i := by
    filter_upwards [hne,hkr] with i hi hkr'
    dsimp only [z]
    omega
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hZ : Tendsto (fun i => (z i:ℝ)/scale i) atTop (𝓝 (N/2)) := by
    have H := (hN.sub (hinv.const_mul ((k:ℝ)*(r:ℝ)))).div_const 2
    rw [mul_zero,sub_zero] at H
    apply H.congr'
    filter_upwards [hAff] with i hi
    have he : (n i:ℝ)=(k:ℝ)*(r:ℝ)+2*(z i:ℝ) := by exact_mod_cast hi
    rw [he]
    ring
  have hu2 := tendsto_half_nat_normalized hU hs
  have hv2 := tendsto_half_nat_normalized hV hs
  have HL := hZ.sub (hu2.const_mul (k:ℝ))
  have HR := (hv2.const_mul (k:ℝ)).sub hZ
  have H := (HL.max HR).add (hinv.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at H
  have Hnorm : max (N/2-(k:ℝ)*(U/2)) ((k:ℝ)*(V/2)-N/2) =
      max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2 := by
    rw [show N/2-(k:ℝ)*(U/2)=(N-(k:ℝ)*U)/2 by ring,
        show (k:ℝ)*(V/2)-N/2=((k:ℝ)*V-N)/2 by ring]
    rcases le_total (N-(k:ℝ)*U) ((k:ℝ)*V-N) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2))]
  rw [Hnorm] at H
  have Hε := H.eventually (gt_mem_nhds (show max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2 <
    max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2+ε by linarith))
  filter_upwards [Hε,huv,hn,hAff,hs.eventually (eventually_gt_atTop (0:ℝ))] with i hε' hi hni haf hp
  let P := paritySelectedWindow (S i) (u i) (v i) r
  let Q := P.image (fun x => x/2)
  have hQmem : ∀ x∈Q, r+2*x∈S i := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hp := (Finset.mem_filter.mp hy).2
    have he : r+2*(y/2)=y := by have hmod := hp.2; omega
    exact he.symm ▸ hp.1
  have HE := repeated_actual_affineClass_endpoint (S i) Q (Nat.div_le_div_right hi)
    (halve_subset (u i) (v i) r) hQmem hni haf hk
  have hCard : Q.card=P.card := halve_card (u i) (v i) r
  rw [hCard] at HE
  have H' := Int.cast_mono (R:=ℝ) HE
  have HR' :
      (P.card:ℝ)*(k:ℝ)≤max ((z i:ℝ)-(k:ℝ)*((u i/2:ℕ):ℝ))
        ((k:ℝ)*((v i/2:ℕ):ℝ)-(z i:ℝ))+(k:ℝ) := by
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_max] using H'
  have HD := div_le_div_of_nonneg_right HR' hp.le
  rw [add_div,show (P.card:ℝ)*(k:ℝ)/scale i=(k:ℝ)*((P.card:ℝ)/scale i) by ring] at HD
  have hmax : max ((z i:ℝ)-(k:ℝ)*((u i/2:ℕ):ℝ))
      ((k:ℝ)*((v i/2:ℕ):ℝ)-(z i:ℝ))/scale i =
      max (((z i:ℝ)-(k:ℝ)*((u i/2:ℕ):ℝ))/scale i)
        (((k:ℝ)*((v i/2:ℕ):ℝ)-(z i:ℝ))/scale i) := by
    rcases le_total ((z i:ℝ)-(k:ℝ)*((u i/2:ℕ):ℝ)) ((k:ℝ)*((v i/2:ℕ):ℝ)-(z i:ℝ)) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hp.le)]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hp.le)]
  rw [hmax] at HD
  simp only [sub_div,mul_div_assoc] at HD
  simp only [mul_one_div] at hε'
  exact HD.trans hε'.le

/-- The prior even-fold endpoint interface. -/
theorem eventually_paritySelectedWindow_endpoint
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (u v n : ℕ→ℕ) (r k : ℕ)
    (hk : 2≤k) (hkEven : 2∣k) {U V N : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hU : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 V))
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (huv : ∀ᶠ i in atTop, u i≤v i)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hne : ∀ᶠ i in atTop, 2∣n i)
    (hkr : ∀ᶠ i in atTop, k*r≤n i) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in atTop, (k:ℝ)*(((paritySelectedWindow (S i) (u i) (v i) r).card:ℝ)/scale i) ≤
      max (N-(k:ℝ)*U) ((k:ℝ)*V-N)/2+ε :=
  eventually_paritySelectedWindow_endpoint_of_mul_even S scale u v n r k hk
    (dvd_mul_of_dvd_left hkEven r) hs hU hV hN huv hn hne hkr ε hε

/-- The simpler dimension-only half-width bound for an actual parity
window. No avoidance or arity hypothesis occurs here. -/
theorem eventually_paritySelectedWindow_width
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (u v : ℕ→ℕ) (r : ℕ)
    {U V : ℝ} (hs : Tendsto scale atTop atTop)
    (hU : Tendsto (fun i => (u i:ℝ)/scale i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i:ℝ)/scale i) atTop (𝓝 V))
    (huv : ∀ᶠ i in atTop, u i≤v i) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in atTop, ((paritySelectedWindow (S i) (u i) (v i) r).card:ℝ)/scale i ≤ (V-U)/2+ε := by
  have hu2 := tendsto_half_nat_normalized hU hs
  have hv2 := tendsto_half_nat_normalized hV hs
  have hi : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have H := (hv2.sub hu2).add hi
  rw [add_zero,show V/2-U/2=(V-U)/2 by ring] at H
  have Hε := H.eventually (gt_mem_nhds (show (V-U)/2<(V-U)/2+ε by linarith))
  filter_upwards [Hε,huv,hs.eventually (eventually_gt_atTop (0:ℝ))] with i he hi hp
  have hCard := Finset.card_le_card (halve_subset (S:=S i) (u i) (v i) r)
  rw [halve_card,Nat.card_Icc] at hCard
  have hhalf : u i/2≤v i/2 := Nat.div_le_div_right hi
  have H' : ((paritySelectedWindow (S i) (u i) (v i) r).card:ℝ)≤
      (((v i/2:ℕ):ℝ)+1)-((u i/2:ℕ):ℝ) := by
    have HH : ((paritySelectedWindow (S i) (u i) (v i) r).card:ℝ)≤
      (((v i/2+1-u i/2:ℕ):ℕ):ℝ) := by exact_mod_cast hCard
    rw [Nat.cast_sub (show u i/2≤v i/2+1 by omega),Nat.cast_add,Nat.cast_one] at HH
    exact HH
  have H'' := div_le_div_of_nonneg_right H' hp.le
  rw [sub_div,add_div] at H''
  linarith only [H'',he]

end JSP000299
