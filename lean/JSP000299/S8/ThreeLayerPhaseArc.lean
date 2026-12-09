import JSP000299.Certificates.CentralRealization
import JSP000299.AperyPhase

open Filter Topology

namespace JSP000299.S8
open Certificates

private theorem cast_sub_limit_of_strict
    {scale : ℕ→ℝ} {x y : ℕ→ℕ} {X Y : ℝ}
    (hs : Tendsto scale atTop atTop) (hlt : Y<X)
    (hx : Tendsto (fun k => (x k:ℝ)/scale k) atTop (𝓝 X))
    (hy : Tendsto (fun k => (y k:ℝ)/scale k) atTop (𝓝 Y)) :
    Tendsto (fun k => ((x k-y k:ℕ):ℝ)/scale k) atTop (𝓝 (X-Y)) := by
  apply (hx.sub hy).congr'
  filter_upwards [hy.eventually_lt hx hlt,hs.eventually (eventually_gt_atTop (0:ℝ))] with k hk hsk
  have hle : y k≤x k := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hsk).1 hk |>.le
  rw [Nat.cast_sub hle,sub_div]

/-- Exact moving-limit passage for three aligned first-appearance windows.
All three intervals share a single residue-arc budget. -/
theorem realized_three_apery_arc_budget
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (a : ℕ→ℕ) {A E δ : ℝ}
    (hA : 0<A) (hd : 0≤δ) (hdA : δ<A) (hspan : 2*A+δ<E)
    (ha : Tendsto (fun i => (a i:ℝ)/scale i) atTop (𝓝 A))
    (hamem : ∀ᶠ i in atTop, a i∈S i) :
    (aperyMass F A E-aperyMass F A (E-δ))+
      (aperyMass F A (E-A)-aperyMass F A (E-A-δ))+
      (aperyMass F A (E-2*A)-aperyMass F A (E-2*A-δ)) ≤ δ := by
  classical
  let T (i : ℕ) := ⌊E*scale i⌋₊
  let d (i : ℕ) := ⌊δ*scale i⌋₊
  have hE0 : 0≤E := by linarith only [hA,hd,hspan]
  have hT : Tendsto (fun i => (T i:ℝ)/scale i) atTop (𝓝 E) :=
    JSP000299.tendsto_floor_mul_div scale p.scaleTop E hE0
  have hdlim : Tendsto (fun i => (d i:ℝ)/scale i) atTop (𝓝 δ) :=
    JSP000299.tendsto_floor_mul_div scale p.scaleTop δ hd
  have hscale := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have haPos : ∀ᶠ i in atTop, 0<a i := by
    filter_upwards [ha.eventually (lt_mem_nhds hA)] with i hi
    by_contra! hz
    have he : a i=0 := by omega
    simpa only [he,Nat.cast_zero,zero_div,lt_self_iff_false] using hi
  let w (j i : ℕ) := JSP000299.aperyPrefix (S i) (a i) (T i-j*a i) \
    JSP000299.aperyPrefix (S i) (a i) (T i-j*a i-d i)
  have hw (j : ℕ) (hja : (j:ℝ)*A+δ<E) :
      Tendsto (fun i => ((w j i).card:ℝ)/scale i) atTop
        (𝓝 (aperyMass F A (E-(j:ℝ)*A)-aperyMass F A (E-(j:ℝ)*A-δ))) := by
    have hjlim : Tendsto (fun i => ((j*a i:ℕ):ℝ)/scale i) atTop (𝓝 ((j:ℝ)*A)) := by
      simpa only [Nat.cast_mul,mul_div_assoc] using ha.const_mul (j:ℝ)
    have htop := cast_sub_limit_of_strict p.scaleTop (by linarith only [hd,hja]) hT hjlim
    have hlo := cast_sub_limit_of_strict p.scaleTop (by linarith only [hja]) htop hdlim
    have h1 := JSP000299.tendsto_apery_of_prefixLimit p htop haPos hamem ha
    have h2 := JSP000299.tendsto_apery_of_prefixLimit p hlo haPos hamem ha
    apply (h1.sub h2).congr'
    apply Eventually.of_forall
    intro i
    have hsub := JSP000299.aperyPrefix_mono (S i) (a i) (Nat.sub_le (T i-j*a i) (d i))
    dsimp only [w]
    rw [← sub_div, ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
  have h0 := hw 0 (by norm_num; linarith only [hA,hspan])
  have h1 := hw 1 (by norm_num; linarith only [hA,hspan])
  have h2 := hw 2 (by norm_num; linarith only [hspan])
  have hwlim := (h0.add h1).add h2
  norm_num at hwlim
  apply le_of_tendsto_of_tendsto hwlim hdlim
  have hlim2 : Tendsto (fun i => ((2*a i+d i:ℕ):ℝ)/scale i) atTop (𝓝 (2*A+δ)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc] using
      (ha.const_mul (2:ℝ)).add hdlim
  filter_upwards [hscale,hdlim.eventually_lt ha hdA,hlim2.eventually_lt hT hspan] with i hi hda h2E
  have hda' : d i ≤ a i := by exact_mod_cast ((div_lt_div_iff_of_pos_right hi).1 hda).le
  have h2E' : 2*a i+d i ≤ T i := by exact_mod_cast ((div_lt_div_iff_of_pos_right hi).1 h2E).le
  have h := JSP000299.apery_aligned_window_joint_bound (S i) (a i) (T i) (d i) {0,1,2} hda' (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · omega
    · omega
    · exact h2E')
  have hsum : (w 0 i).card+(w 1 i).card+(w 2 i).card ≤ d i := by
    simpa [w,add_assoc] using h
  have hR : ((w 0 i).card:ℝ)+(w 1 i).card+(w 2 i).card ≤ d i := by exact_mod_cast hsum
  simpa only [← add_div] using div_le_div_of_nonneg_right hR hi.le

end JSP000299.S8
