import JSP000299.RepeatedEndpoint
import JSP000299.SemigroupWindowLimit

open Filter Topology
open scoped Classical

namespace JSP000299

private theorem max_div_normalize (x y z : ℝ) (hz : 0≤z) :
    max x y / z = max (x/z) (y/z) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hz)]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hz)]

private theorem integer_max_cast_real (x y : ℤ) : ((max x y : ℤ) : ℝ)=max (x:ℝ) (y:ℝ) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (show (x:ℝ)≤(y:ℝ) by exact_mod_cast h)]
  · rw [max_eq_left h,max_eq_left (show (y:ℝ)≤(x:ℝ) by exact_mod_cast h)]

/-- Endpoint rule in physical profile units for a genuine selected window
and an actual extra summand. Unlike an interior Lev-band rule, this
closed upper inequality does not lose the limiting endpoint. -/
theorem repeated_profile_endpoint_bound
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (u v n w : ℕ → ℕ) (k : ℕ) (hk : 2≤k)
    {U V N W : ℝ}
    (hulo : ∀ᶠ i in atTop, 0<u i) (huv : ∀ᶠ i in atTop, u i≤v i)
    (hn : ∀ᶠ i in atTop, n i ∉ S i) (hw : ∀ᶠ i in atTop, w i∈S i)
    (hU : Tendsto (fun i => (u i : ℝ)/scale i) atTop (𝓝 U))
    (hV : Tendsto (fun i => (v i : ℝ)/scale i) atTop (𝓝 V))
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (hW : Tendsto (fun i => (w i : ℝ)/scale i) atTop (𝓝 W)) :
    (k : ℝ)*(F V-F U) ≤ max (N-W-(k : ℝ)*U) ((k : ℝ)*V-(N-W)) := by
  have hmass := (tendsto_semigroup_closedWindow_of_prefixLimit p u v hulo huv hU hV).const_mul
    (k : ℝ)
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hL := (hN.sub hW).sub (hU.const_mul (k : ℝ))
  have hR := (hV.const_mul (k : ℝ)).sub (hN.sub hW)
  have H := (hL.max hR).add (hinv.const_mul (k : ℝ))
  rw [mul_zero, add_zero] at H
  apply le_of_tendsto_of_tendsto hmass H
  filter_upwards [huv,hn,hw,p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi hni hwi hsi
  let P := (Finset.Icc (u i) (v i)).filter (· ∈ S i)
  have h := repeated_endpoint_bound (S i) P hi (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2) hwi hni hk
  have hall :
      (P.card : ℝ)*(k : ℝ) ≤
      max ((n i : ℝ)-(w i : ℝ)-(k : ℝ)*(u i : ℝ))
        ((k : ℝ)*(v i : ℝ)-((n i : ℝ)-(w i : ℝ)))+(k : ℝ) := by
    have HH := Int.cast_mono (R:=ℝ) h
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sub,
      integer_max_cast_real] using HH
  have Hdiv := div_le_div_of_nonneg_right hall hsi.le
  convert Hdiv using 1
  · change (k : ℝ)*((P.card : ℝ)/scale i) = ((P.card : ℝ)*(k : ℝ))/scale i
    ring
  · rw [add_div,max_div_normalize _ _ _ hsi.le]
    push_cast
    simp only [sub_div,mul_div_assoc,mul_one_div]

/-- Practical finite-to-profile endpoint bound for fixed positive real
window coordinates and no added summand. -/
theorem repeated_fixedWindow_endpoint_bound
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n : ℕ → ℕ) (k : ℕ) (hk : 2≤k)
    {U V N : ℝ} (hU0 : 0<U) (hUV : U≤V)
    (hn : ∀ᶠ i in atTop, n i∉S i)
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N)) :
    (k : ℝ)*(F V-F U) ≤ max (N-(k : ℝ)*U) ((k : ℝ)*V-N) := by
  let u (i : ℕ) := ⌊U*scale i⌋₊
  let v (i : ℕ) := ⌊V*scale i⌋₊
  have hU : Tendsto (fun i => (u i : ℝ)/scale i) atTop (𝓝 U) :=
    tendsto_floor_mul_div scale p.scaleTop U hU0.le
  have hV : Tendsto (fun i => (v i : ℝ)/scale i) atTop (𝓝 V) :=
    tendsto_floor_mul_div scale p.scaleTop V (hU0.le.trans hUV)
  have hspos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hup : ∀ᶠ i in atTop, 0<u i := by
    filter_upwards [hU.eventually (lt_mem_nhds hU0)] with i hi
    by_contra! h
    have hz : u i=0 := Nat.eq_zero_of_le_zero h
    simpa only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] using hi
  have huv : ∀ᶠ i in atTop, u i≤v i :=
    hspos.mono (fun i hi => Nat.floor_mono (mul_le_mul_of_nonneg_right hUV hi.le))
  have hw : Tendsto (fun i => ((0 : ℕ) : ℝ)/scale i) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_zero,zero_div]
    exact tendsto_const_nhds
  simpa only [sub_zero] using repeated_profile_endpoint_bound p u v n (fun _ => 0) k hk hup huv
    hn (Eventually.of_forall (fun i => (S i).zero_mem)) hU hV hN hw

end JSP000299
