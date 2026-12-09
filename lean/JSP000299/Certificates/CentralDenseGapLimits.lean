import JSP000299.Certificates.CentralDenseGapBounds
import JSP000299.Certificates.CentralDenseWindowLimits
import JSP000299.Certificates.CentralDenseWindowBudget

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

private theorem mul_norm_limit
    {scale : ℕ→ℝ} {f : ℕ→ℕ} {F : ℝ}
    (h : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F)) (k : ℕ) :
    Tendsto (fun i => ((k*f i:ℕ):ℝ)/scale i) atTop (𝓝 ((k:ℝ)*F)) := by
  simpa only [Nat.cast_mul,mul_div_assoc] using h.const_mul (k:ℝ)

private theorem add_norm_limit
    {scale : ℕ→ℝ} {f g : ℕ→ℕ} {F G : ℝ}
    (hf : Tendsto (fun i => (f i:ℝ)/scale i) atTop (𝓝 F))
    (hg : Tendsto (fun i => (g i:ℝ)/scale i) atTop (𝓝 G)) :
    Tendsto (fun i => ((f i+g i:ℕ):ℝ)/scale i) atTop (𝓝 (F+G)) := by
  simpa only [Nat.cast_add,add_div] using hf.add hg

/-- The exact integer gap allowance in the later bands satisfies the
fixed strict 0.092 normalized threshold. Clipped differences are kept
as positive parts, so the exact equality construction is included. -/
theorem actualGap_eventually_small
    {scale : ℕ→ℝ} {a m n cap d : ℕ→ℕ} {A M w : ℝ}
    (loc : Location A M w) (hs : Tendsto scale atTop atTop)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hm : Tendsto (fun i => (m i:ℝ)/scale i) atTop (𝓝 M))
    (hn : Tendsto (fun i => (n i:ℝ)/scale i) atTop (𝓝 N₀))
    (hc : Tendsto (fun i => (cap i:ℝ)/scale i) atTop (𝓝 C₀))
    (hd : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 (earlyHoles A M w))) :
    ∀ᶠ i in atTop, (actualGapBound (a i) (m i) (n i) (cap i) (d i):ℝ)/scale i<92/1000 := by
  let D := earlyHoles A M w
  have h₂ : Tendsto (fun i => ((2*d i:ℕ):ℝ)/scale i) atTop (𝓝 (2*D)) := by
    simpa only [Nat.cast_ofNat,D] using mul_norm_limit hd 2
  have h₉ : Tendsto (fun i => ((9*m i:ℕ):ℝ)/scale i) atTop (𝓝 (9*M)) := by
    simpa only [Nat.cast_ofNat] using mul_norm_limit hm 9
  have h₁₀ : Tendsto (fun i => ((10*a i:ℕ):ℝ)/scale i) atTop (𝓝 (10*A)) := by
    simpa only [Nat.cast_ofNat] using mul_norm_limit ha 10
  have h₄ : Tendsto (fun i => ((4*m i:ℕ):ℝ)/scale i) atTop (𝓝 (4*M)) := by
    simpa only [Nat.cast_ofNat] using mul_norm_limit hm 4
  have L₁ := normalized_truncated_sub hs (add_norm_limit h₁₀ h₂) hn
  have L₂ := normalized_truncated_sub hs (add_norm_limit hn h₂) h₉
  have L₃ := normalized_truncated_sub hs hc h₄
  have hf := outer_band_budget loc
  have eHi := loc.excess_budget.2
  have dHi := loc.hole_budget
  have h0 : (0:ℝ)<92/1000 := by norm_num
  have L₁' := L₁.eventually (gt_mem_nhds (show max 0 (10*A+2*D-N₀)<92/1000 from
    max_lt h0 (by have h := hf.2.1; linarith only [h,eHi])))
  have L₂' := L₂.eventually (gt_mem_nhds (show max 0 (N₀+2*D-9*M)<92/1000 from
    max_lt h0 (by have h := hf.2.2.1; linarith only [h,eHi])))
  have L₃' := L₃.eventually (gt_mem_nhds (show max 0 (C₀-4*M)<92/1000 from
    max_lt h0 (by have h := hf.2.2.2.2; linarith only [h,eHi])))
  have h₂' := h₂.eventually (gt_mem_nhds (show 2*D<92/1000 by linarith only [eHi,dHi]))
  filter_upwards [L₁',L₂',L₃',h₂',hs.eventually (eventually_gt_atTop (0:ℝ))] with i hi1 hi2 hi3 hi0 hpos
  apply (div_lt_iff₀ hpos).2
  simp only [actualGapBound,Nat.cast_max]
  exact max_lt ((div_lt_iff₀ hpos).1 hi0) (max_lt ((div_lt_iff₀ hpos).1 hi1)
    (max_lt ((div_lt_iff₀ hpos).1 hi2) ((div_lt_iff₀ hpos).1 hi3)))

end JSP000299.Certificates.CentralDense
