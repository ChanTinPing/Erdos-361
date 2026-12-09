import JSP000299.AperyLimit
import JSP000299.KneserApery
import Mathlib.Algebra.BigOperators.Ring.List

open Filter Topology

namespace JSP000299

private theorem prefix_apery_mono (S : AddSubmonoid ℕ) (a : ℕ) {u v : ℕ} (huv : u ≤ v) :
    aperyPrefix S a u ⊆ aperyPrefix S a v := by
  classical
  apply Finset.image_subset_image
  intro x hx
  obtain ⟨hh, hxS⟩ := Finset.mem_filter.mp hx
  have hxu := (Finset.mem_Icc.mp hh).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hxu.trans huv⟩, hxS⟩

private theorem eventually_all_small_dvd (n : ℕ → ℕ)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, d ∣ n i) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ d : ℕ, 0 < d → d ≤ K → d ∣ n i := by
  induction K with
  | zero => exact Eventually.of_forall (by intro _ _ _ _; omega)
  | succ K ih =>
    filter_upwards [ih, hdeep (K+1) (by omega)] with i hi hj
    intro d hd hdk
    by_cases e : d ≤ K
    · exact hi d hd e
    · have he : d = K+1 := by omega
      rwa [he]

private theorem tendsto_list_map_sum {α : Type*} (ts : List α) (u : ℕ → α → ℝ) (v : α → ℝ)
    (h : ∀ t ∈ ts, Tendsto (fun i => u i t) atTop (𝓝 (v t))) :
    Tendsto (fun i => (ts.map (u i)).sum) atTop (𝓝 ((ts.map v).sum)) := by
  induction ts with
  | nil => simpa using tendsto_const_nhds (x := (0:ℝ))
  | cons t ts ih =>
    simpa only [List.map_cons, List.sum_cons] using (h t (by simp)).add
      (ih (fun r hr => h r (by simp [hr])))

private theorem list_nat_sum_div {α : Type*} (ts : List α) (u : α → ℕ) (s : ℝ) :
    (((ts.map u).sum : ℕ) : ℝ) / s = (ts.map (fun t => (u t : ℝ) / s)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

private theorem tendsto_div_nat_succ_zero (L : ℝ) :
    Tendsto (fun k : ℕ => L / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp h).const_mul L

/-- The actual limiting consequences of a sequence of true moduli. Unlike
a signed formal certificate, a physical row must have nonnegative thresholds. -/
structure RealizedAperyRules (F : ℝ → ℝ) (N b : ℝ) : Prop where
  positive : 0 < b
  monotone : Monotone (fun t => F t - F (t-b))
  capacity : ∀ t, F t - F (t-b) ≤ b
  targetWindow : ∀ ts : List ℝ, (∀ t ∈ ts, 0 ≤ t) → ts.sum ≤ N+b →
    (ts.map (fun t => F t - F (t-b))).sum ≤ b

/-- A genuine finite Apéry inequality passes to the real limit at every fixed
admissible row, including equality of the real budget. No fixed integer K is
silently exchanged with the source limit: first pass each finite K, then let
K increase. Closing the budget uses a common factor increasing to one. -/
theorem realized_apery_rules_of_prefixLimit
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) {N b : ℝ} (hb : 0 < b)
    (hn : ∀ᶠ i in atTop, n i ∉ S i)
    (hdeep : ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, d ∣ n i)
    (hapos : ∀ᶠ i in atTop, 0 < a i) (hmem : ∀ᶠ i in atTop, a i ∈ S i)
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (ha : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 b)) :
    RealizedAperyRules F N b := by
  classical
  let mass := fun t => F t - F (t-b)
  let T : ℕ → ℝ → ℕ := fun i t => ⌊t * scale i⌋₊
  let W : ℕ → ℝ → ℕ := fun i t => (aperyPrefix (S i) (a i) (T i t)).card
  have hpos := hp.scaleTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hN0 : 0 ≤ N := ge_of_tendsto hN (hpos.mono (fun i hi => by positivity))
  have hbudPos : 0 < N+b := by linarith
  have hlimT (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun i => (T i t : ℝ)/scale i) atTop (𝓝 t) :=
    tendsto_floor_mul_div scale hp.scaleTop t ht
  have hlimW (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun i => (W i t : ℝ)/scale i) atTop (𝓝 (mass t)) :=
    tendsto_apery_of_prefixLimit hp (hlimT t ht) hapos hmem ha
  have hzero (t : ℝ) (ht : t ≤ 0) : mass t = 0 := by
    dsimp [mass]
    rw [hp.vanish t ht, hp.vanish (t-b) (by linarith), sub_zero]
  have hmassNonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ mass t :=
    ge_of_tendsto (hlimW t ht) (hpos.mono (fun i hi => by positivity))
  have hmono : Monotone mass := by
    intro t u htu
    by_cases ht : 0 ≤ t
    · have hu := ht.trans htu
      apply le_of_tendsto_of_tendsto (hlimW t ht) (hlimW u hu)
      filter_upwards [hpos] with i hi
      apply div_le_div_of_nonneg_right _ hi.le
      have htu' : T i t ≤ T i u := Nat.floor_mono (mul_le_mul_of_nonneg_right htu hi.le)
      exact_mod_cast Finset.card_le_card (prefix_apery_mono (S i) (a i) htu')
    · rw [hzero t (by linarith)]
      by_cases hu : 0 ≤ u
      · exact hmassNonneg u hu
      · rw [hzero u (by linarith)]
  have hcap (t : ℝ) : mass t ≤ b := by
    by_cases ht : 0 ≤ t
    · apply le_of_tendsto_of_tendsto (hlimW t ht) ha
      filter_upwards [hpos, hapos] with i hi hia
      letI : NeZero (a i) := ⟨hia.ne'⟩
      apply div_le_div_of_nonneg_right _ hi.le
      have hc := Finset.card_le_univ (aperyPrefix (S i) (a i) (T i t))
      rw [ZMod.card] at hc
      exact_mod_cast hc
    · rw [hzero t (by linarith)]
      exact hb.le
  have hstrict (ts : List ℝ) (hts : ∀ t ∈ ts, 0 ≤ t) (hst : ts.sum < N+b) :
      (ts.map mass).sum ≤ b := by
    by_cases hh : 2 ≤ ts.length
    · let L : ℝ := (ts.length-2 : ℕ)
      have hSumT : Tendsto (fun i => ((ts.map (T i)).sum : ℝ)/scale i) atTop (𝓝 ts.sum) := by
        simpa only [list_nat_sum_div, List.map_id] using
          tendsto_list_map_sum ts (fun i t => (T i t : ℝ)/scale i) id
            (fun t ht => hlimT t (hts t ht))
      have hSumW : Tendsto (fun i => ((ts.map (W i)).sum : ℝ)/scale i) atTop
          (𝓝 ((ts.map mass).sum)) := by
        simpa only [list_nat_sum_div] using
          tendsto_list_map_sum ts (fun i t => (W i t : ℝ)/scale i) mass
            (fun t ht => hlimW t (hts t ht))
      have hSumN : Tendsto (fun i => (((n i+a i : ℕ) : ℝ))/scale i) atTop (𝓝 (N+b)) := by
        simpa only [Nat.cast_add, add_div] using hN.add ha
      have hbud := Filter.Tendsto.eventually_lt hSumT hSumN hst
      have hknown (K : ℕ) : (ts.map mass).sum ≤ b*(1+L/((K : ℝ)+1)) := by
        apply le_of_tendsto_of_tendsto hSumW (ha.mul_const _)
        filter_upwards [hpos, hapos, hmem, hn, hbud, eventually_all_small_dvd n hdeep K] with
          i hi hia him hni hti hdi
        letI : NeZero (a i) := ⟨hia.ne'⟩
        have hTsum : (ts.map (T i)).sum < n i+a i := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hi).mp hti
        have hc := apery_row_cardinality_bound (S i) (n i) K (ts.map (T i)) him hni hTsum
          (by simpa only [List.length_map] using hh) hdi
        simp only [List.map_map, Function.comp_def, List.length_map] at hc
        change (ts.map (W i)).sum ≤ a i + (ts.length - 2) * (a i / (K+1)) at hc
        have hcast :
            ((ts.map (W i)).sum : ℝ) ≤ (a i : ℝ)+L*((a i/(K+1) : ℕ) : ℝ) := by
          dsimp only [L]
          exact_mod_cast hc
        have hK : 0 < (K : ℝ)+1 := by positivity
        have hquot : ((a i/(K+1) : ℕ) : ℝ) ≤ (a i : ℝ)/((K : ℝ)+1) := by
          apply (le_div_iff₀ hK).2
          exact_mod_cast (Nat.div_mul_le_self (a i) (K+1))
        have hL : 0 ≤ L := by positivity
        have hc' := hcast.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hquot hL))
        calc
          ((ts.map (W i)).sum : ℝ)/scale i ≤
              ((a i : ℝ)+L*((a i : ℝ)/((K : ℝ)+1)))/scale i :=
            div_le_div_of_nonneg_right hc' hi.le
          _ = (a i : ℝ)/scale i * (1+L/((K : ℝ)+1)) := by ring
      have hKlimit : Tendsto (fun K : ℕ => b*(1+L/((K : ℝ)+1))) atTop (𝓝 b) := by
        simpa only [add_zero, mul_one] using
          (tendsto_const_nhds (x:= (1:ℝ))).add (tendsto_div_nat_succ_zero L) |>.const_mul b
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hKlimit (Eventually.of_forall hknown)
    · cases ts with
      | nil => simpa using hb.le
      | cons t ts =>
        cases ts with
        | nil => simpa using hcap t
        | cons u us => simpa using hh
  refine ⟨hb, hmono, hcap, ?_⟩
  intro ts hts hsum
  let θ : ℕ → ℝ := fun j => 1-1/((j : ℝ)+1)
  have hθ : Tendsto θ atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_div_nat_succ_zero 1)
  have hcont : Continuous mass := hp.continuous.sub (hp.continuous.comp
    (continuous_id.sub continuous_const))
  have H : Tendsto (fun j => (ts.map (fun t => mass (θ j*t))).sum) atTop
      (𝓝 ((ts.map mass).sum)) := by
    apply tendsto_list_map_sum
    intro t _
    have ht : Tendsto (fun j => θ j * t) atTop (𝓝 t) := by
      simpa only [one_mul] using hθ.mul_const t
    exact hcont.continuousAt.tendsto.comp ht
  suffices hpoint : ∀ j, (ts.map (fun t => mass (θ j*t))).sum ≤ b by
    exact le_of_tendsto_of_tendsto H tendsto_const_nhds (Eventually.of_forall hpoint)
  intro j
  have hj : 0 < (j : ℝ)+1 := by positivity
  have hθnonneg : 0 ≤ θ j := by
    dsimp [θ]
    exact sub_nonneg.mpr ((div_le_iff₀ hj).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hθlt : θ j < 1 := by
    dsimp [θ]
    exact sub_lt_self _ (by positivity)
  have hsum0 : 0 ≤ ts.sum := List.sum_nonneg hts
  have hsc : θ j*ts.sum < N+b := by
    rcases eq_or_lt_of_le hsum0 with H0 | H0
    · rw [← H0, mul_zero]; exact hbudPos
    · have ht := mul_lt_mul_of_pos_right hθlt H0
      rw [one_mul] at ht
      exact ht.trans_le hsum
  have hwin := hstrict (ts.map (fun t => θ j * t))
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact mul_nonneg hθnonneg (hts t ht))
    (by
      have heq := List.sum_map_mul_left ts id (θ j)
      rw [List.map_id] at heq
      change (ts.map (fun t => θ j * t)).sum = θ j * ts.sum at heq
      rwa [heq])
  simpa only [List.map_map, Function.comp_def] using hwin

end JSP000299
