import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299

/-- Shifted endpoint rule at fixed genuine physical windows. -/
theorem repeated_shifted_fixedWindow_endpoint_bound
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S scale F) (n w : ℕ→ℕ) (k : ℕ) (hk : 2≤k)
    {U V N W : ℝ} (hU0 : 0<U) (hUV : U≤V)
    (hn : ∀ᶠ i in atTop, n i∉S i) (hs : ∀ᶠ i in atTop, w i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N))
    (hW : Tendsto (fun i => (w i:ℝ)/scale i) atTop (𝓝 W)) :
    (k:ℝ)*(F V-F U)≤max (N-W-(k:ℝ)*U) ((k:ℝ)*V-(N-W)) := by
  let u (i : ℕ) := ⌊U*scale i⌋₊
  let v (i : ℕ) := ⌊V*scale i⌋₊
  have hu := tendsto_floor_mul_div scale p.scaleTop U hU0.le
  have hv := tendsto_floor_mul_div scale p.scaleTop V (hU0.le.trans hUV)
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hup : ∀ᶠ i in atTop, 0<u i := by
    filter_upwards [hu.eventually (lt_mem_nhds hU0)] with i hi
    by_contra! h
    change 0<(u i:ℝ)/scale i at hi
    rw [Nat.eq_zero_of_le_zero h] at hi
    norm_num at hi
  have huv : ∀ᶠ i in atTop, u i≤v i :=
    hpos.mono (fun i hi => Nat.floor_mono (mul_le_mul_of_nonneg_right hUV hi.le))
  exact repeated_profile_endpoint_bound p u v n w k hk hup huv hn hs hu hv hN hW

end JSP000299
