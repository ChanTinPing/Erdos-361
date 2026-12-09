import JSP000299.SemigroupCapReflection
import JSP000299.LimitInterface
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Topology
namespace JSP000299

/-- The two original distinct-subset densities differ asymptotically by
exactly c−1/2. This uses the uniform repeated-sum transfer twice and
keeps both integer floor debts explicit. -/
theorem eventually_original_cap_reflection {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |density c n - (density (1-c) n+(c-1/2))| ≤ ε := by
  have hc0 : 0 ≤ c := by linarith
  have hd0 : 0 ≤ 1-c := by linarith
  obtain ⟨N,hN⟩ := uniform_distinct_to_repeat (ε/4) (by positivity)
  have hnatTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hnatTop
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,
    hinv.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn hnN hsmall
  let M := ⌊c*(n:ℝ)⌋₊
  let E := ⌊(1-c)*(n:ℝ)⌋₊
  let L := n-M-1
  let h := (n-1)/2
  let K := h+1-(n-M)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hM : (M:ℝ) ≤ c*(n:ℝ) := Nat.floor_le (mul_nonneg hc0 hnr.le)
  have hE : (E:ℝ) ≤ (1-c)*(n:ℝ) := Nat.floor_le (mul_nonneg hd0 hnr.le)
  have hM' : c*(n:ℝ) < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hE' : (1-c)*(n:ℝ) < (E:ℝ)+1 := Nat.lt_floor_add_one _
  have hMn : M < n := by
    have H := mul_lt_mul_of_pos_right hc1 hnr
    have H' : (M:ℝ)<(n:ℝ) := hM.trans_lt (by simpa only [one_mul] using H)
    exact_mod_cast H'
  have hEn : E ≤ n := by
    have H := mul_le_mul_of_nonneg_right (show 1-c ≤ 1 by linarith) hnr.le
    have H' : (E:ℝ)≤(n:ℝ) := hE.trans (by simpa only [one_mul] using H)
    exact_mod_cast H'
  have hsumH : M+E ≤ n := by
    have HH : (M:ℝ)+(E:ℝ) ≤ (n:ℝ) := by linarith only [hM,hE]
    exact_mod_cast HH
  have hsumL : n ≤ M+E+1 := by
    have HH : (n:ℝ) < (M:ℝ)+(E:ℝ)+2 := by linarith only [hM',hE']
    have HN : n < M+E+2 := by exact_mod_cast HH
    omega
  have hLE : L ≤ E := by dsimp [L]; omega
  have hEL : E ≤ L+1 := by dsimp [L]; omega
  have hMband : n/2 ≤ M := by
    apply Nat.le_floor
    have hH : ((n/2:ℕ):ℝ)*2 ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
    have hHC := mul_le_mul_of_nonneg_right hc hnr.le
    linarith only [hH,hHC]
  have hband : n-M ≤ h+1 := by dsimp [h]; omega
  have hK : (K:ℝ)=(h:ℝ)+1+(M:ℝ)-(n:ℝ) := by
    dsimp only [K]
    rw [Nat.cast_sub hband,Nat.cast_sub hMn.le,Nat.cast_add,Nat.cast_one]
    ring
  have hh₁ : (n:ℝ) ≤ 2*((h:ℝ)+1) := by
    have H : n ≤ 2*(h+1) := by dsimp [h]; omega
    exact_mod_cast H
  have hh₂ : 2*((h:ℝ)+1) ≤ (n:ℝ)+1 := by
    have H : 2*(h+1) ≤ n+1 := by dsimp [h]; omega
    exact_mod_cast H
  have hKD₁ : c-1/2-1/(n:ℝ) ≤ (K:ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ hnr).2
    rw [sub_mul,div_mul_cancel₀ 1 hnr.ne']
    linarith only [hK,hM',hh₁]
  have hKD₂ : (K:ℝ)/(n:ℝ) ≤ c-1/2+1/(n:ℝ) := by
    apply (div_le_iff₀ hnr).2
    rw [add_mul,div_mul_cancel₀ 1 hnr.ne']
    linarith only [hK,hM,hh₂]
  have hreflect : repeatExtremum M n=repeatExtremum L n+K :=
    repeatExtremum_reflect_cap hn hMn hband
  have hReflectR : (repeatExtremum M n:ℝ)/(n:ℝ)=
      (repeatExtremum L n:ℝ)/(n:ℝ)+(K:ℝ)/(n:ℝ) := by rw [hreflect,Nat.cast_add,add_div]
  have hlowHigh : (repeatExtremum M n:ℝ)/(n:ℝ) ≤ density c n := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast repeatExtremum_le_extremum M n) hnr.le
  have hupHigh : density c n ≤ (repeatExtremum M n:ℝ)/(n:ℝ)+ε/4 := by
    have H := hN n hnN M hMn.le
    change (extremum M n:ℝ)/(n:ℝ) ≤ _
    apply (div_le_iff₀ hnr).2
    rwa [add_mul,div_mul_cancel₀ _ hnr.ne']
  have hlowLow : (repeatExtremum L n:ℝ)/(n:ℝ) ≤ density (1-c) n := by
    have H := (repeatExtremum_le_extremum L n).trans (extremum_mono hLE n)
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) hnr.le
  have hupLow : density (1-c) n ≤ (repeatExtremum L n:ℝ)/(n:ℝ)+ε/4+1/(n:ℝ) := by
    have HH := extremum_le_add_capdiff L E n
    have Hd : E-L ≤ 1 := by omega
    have HH' : (extremum E n:ℝ) ≤ (extremum L n:ℝ)+1 := by
      exact_mod_cast HH.trans (Nat.add_le_add_left Hd _)
    have HL := hN n hnN L (hLE.trans hEn)
    change (extremum E n:ℝ)/(n:ℝ) ≤ _
    apply (div_le_iff₀ hnr).2
    rw [add_mul,add_mul,div_mul_cancel₀ _ hnr.ne',div_mul_cancel₀ 1 hnr.ne']
    linarith only [HH',HL]
  rw [hReflectR] at hlowHigh hupHigh
  exact abs_le.mpr ⟨by linarith only [hKD₁,hlowHigh,hupLow,hsmall,hε],
    by linarith only [hKD₂,hupHigh,hlowLow,hsmall,hε]⟩

private theorem liminf_eq_of_eventual_distance_zero (f g : ℕ→ℝ)
    (F₁ F₂ G₁ G₂ : ℝ) (hF₁ : ∀ᶠ n in atTop, F₁ ≤ f n) (hF₂ : ∀ᶠ n in atTop, f n ≤ F₂)
    (hG₁ : ∀ᶠ n in atTop, G₁ ≤ g n) (hG₂ : ∀ᶠ n in atTop, g n ≤ G₂)
    (h : ∀ ε>0, ∀ᶠ n in atTop, |f n-g n| ≤ ε) :
    Filter.liminf f atTop = Filter.liminf g atTop := by
  have hle (u v : ℕ→ℝ) (A B C : ℝ)
      (hu : ∀ᶠ n in atTop, A ≤ u n) (hv : ∀ᶠ n in atTop, B ≤ v n) (hv' : ∀ᶠ n in atTop, v n ≤ C)
      (hab : ∀ ε>0, ∀ᶠ n in atTop, u n ≤ v n+ε) :
      Filter.liminf u atTop ≤ Filter.liminf v atTop := by
    by_contra! hh
    let δ := (Filter.liminf u atTop-Filter.liminf v atTop)/2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hvB := isBoundedUnder_of_eventually_ge hv
    have hvC := (isBoundedUnder_of_eventually_le hv').isCoboundedUnder_ge
    have HB : ∀ᶠ n in atTop, v n+δ≤C+δ := hv'.mono (fun _ hn => by linarith)
    have hvC' := (isBoundedUnder_of_eventually_le HB).isCoboundedUnder_ge
    have H := liminf_le_liminf (hab δ hδ) (isBoundedUnder_of_eventually_ge hu) hvC'
    rw [liminf_add_const atTop v δ hvC hvB] at H
    dsimp only [δ] at H
    linarith only [H,hh]
  apply le_antisymm (hle f g F₁ G₁ G₂ hF₁ hG₁ hG₂ _) (hle g f G₁ F₁ F₂ hG₁ hF₁ hF₂ _)
  · intro ε hε
    filter_upwards [h ε hε] with n hn
    have H := (abs_le.mp hn).2
    linarith
  · intro ε hε
    filter_upwards [h ε hε] with n hn
    have H := (abs_le.mp hn).1
    linarith

/-- Original lower-limit complement duality for every cap between half
and one. It makes no hypothesis about any alpha/Apéry upper-bound proof. -/
theorem liminf_density_reflect_cap {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) :
    Filter.liminf (density c) atTop = Filter.liminf (density (1-c)) atTop+(c-1/2) := by
  have hnon (x : ℝ) (n : ℕ) : 0 ≤ density x n := by unfold density; positivity
  have hcl : 0 ≤ c := by linarith
  have hdl : 0 ≤ 1-c := by linarith
  have h := liminf_eq_of_eventual_distance_zero (density c) (fun n => density (1-c) n+(c-1/2))
    0 c (c-1/2) (1/2)
    (Eventually.of_forall (hnon c)) (Eventually.of_forall (density_le_cap hcl))
    (Eventually.of_forall (fun n => by have H := hnon (1-c) n; linarith))
    (Eventually.of_forall (fun n => by have H := density_le_cap hdl (n:=n); linarith))
    (eventually_original_cap_reflection hc hc1)
  rw [h,liminf_add_const atTop (density (1-c)) (c-1/2)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (density_le_cap hdl))).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (hnon (1-c))))]

end JSP000299
