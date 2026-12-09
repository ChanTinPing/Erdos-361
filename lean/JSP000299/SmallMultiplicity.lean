import JSP000299.BalancedLayers
import JSP000299.AperyLimitRows
import Mathlib.Tactic.FieldSimp

open Filter Topology
open scoped Classical

namespace JSP000299

private theorem closedPrefix_sum_lastLayers (S : AddSubmonoid ℕ) {a E : ℕ}
    (ha0 : 0<a) (ha : a ∈ S) (L : ℕ) (hL : L*a ≤ E) :
    (closedPrefix S E).card = (closedPrefix S (E-L*a)).card +
      ∑ i ∈ Finset.range L, (aperyPrefix S a (E-i*a)).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul] at hL
    have hSplit := closedPrefix_card_split S ha0 ha (show a ≤ E-L*a by omega)
    rw [Finset.sum_range_succ, ih (by omega), hSplit, Nat.succ_mul, Nat.sub_sub]
    omega

private theorem natThreshold_sum_add (js : List ℕ) (E a : ℕ) (h : ∀ j ∈ js, j*a ≤ E) :
    (js.map (fun j => E-j*a)).sum + js.sum*a = js.length*E := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hh := Nat.sub_add_cancel (h j (by simp))
    have hi := ih (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
    omega

private theorem smallK_dvd_eventually (n : ℕ → ℕ)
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

/-- A finite complete-average bound, valid even when the number of levels is
unbounded. The Kneser loss is paid in proportion to the physical cap, not
the number of layers alone. This replaces the analytic area/rank argument
when the normalized least positive element tends to zero. -/
theorem balanced_finite_small_multiplicity_count (S : AddSubmonoid ℕ) {a : ℕ}
    (ha0 : 0<a) (ha : a ∈ S) (hmin : ∀ x ∈ S, 0<x → a≤x)
    (n E T K : ℕ) (hn : n ∉ S) (hT : 2≤T)
    (hbudget : T*E+(2*T+1)*a < 2*n)
    (hdiv : ∀ d : ℕ, 0<d → d≤K → d ∣ n) :
    ((closedPrefix S E).card : ℝ) ≤ 1+(E : ℝ)/(T : ℝ)+(E : ℝ)/((K : ℝ)+1) := by
  letI : NeZero a := ⟨ha0.ne'⟩
  let L := E/a
  let J := T*(L-1)/2
  have hLa : L*a ≤ E := Nat.div_mul_le_self E a
  have hEL : E < L*a+a := by
    have hh := Nat.lt_mul_div_succ E ha0
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a] at hh
    exact hh
  have hzero : closedPrefix S (E-L*a)={0} := by
    ext x
    simp only [closedPrefix, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hxS⟩
      by_contra hne
      have h := hmin x hxS (Nat.pos_of_ne_zero hne)
      omega
    · intro hx
      subst x
      exact ⟨Nat.zero_le _,S.zero_mem⟩
  let W (j : ℕ) := (aperyPrefix S a (E-j*a)).card
  have hsplit : (closedPrefix S E).card = 1+∑ i ∈ Finset.range L, W i := by
    simpa only [hzero, Finset.card_singleton, W] using closedPrefix_sum_lastLayers S ha0 ha L hLa
  obtain ⟨rows,hrows,havg⟩ := exists_balanced_layer_rows L T hT
  have hrow (i : ℕ) (hi : i ∈ Finset.range L) :
      ((rows i).map W).sum ≤ a+(T-2)*(a/(K+1)) := by
    let Ts := (rows i).map (fun j => E-j*a)
    obtain ⟨hlen,hmem,hjs⟩ := hrows i (Finset.mem_range.mp hi)
    have hJ : J ≤ (rows i).sum := hjs
    have hE := natThreshold_sum_add (rows i) E a (fun j hj =>
      (Nat.mul_le_mul_right a (show j≤L by have hh := hmem j hj; omega)).trans hLa)
    rw [hlen] at hE
    have hz : (Ts).sum + (rows i).sum*a = T*E := hE
    have hTlift : T*L ≤ 2*J+(T+1) := by
      have hv : T*(L-1) ≤ 2*J+1 := by dsimp only [J]; omega
      have hxt : T*L ≤ T*(L-1)+T := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hr : T*(L*a) ≤ 2*(J*a)+(T+1)*a := by
      simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right a hTlift
    have hte0 : T*E ≤ T*(L*a)+T*a := by
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left T hEL.le
    have hw := Nat.mul_le_mul_right a hJ
    have hfactor : (T+1)*a+T*a=(2*T+1)*a := by ring
    have hTs : Ts.sum < n+a := by omega
    have hlen' : Ts.length=T := by simp [Ts,hlen]
    have hc := apery_row_cardinality_bound S n K Ts ha hn hTs (by rwa [hlen']) hdiv
    simpa only [hlen', Ts, W, List.map_map, Function.comp_def] using hc
  have hrowR (i : ℕ) (hi : i ∈ Finset.range L) :
      ((rows i).map (fun j => (W j : ℝ))).sum ≤
        (a : ℝ)+((T-2 : ℕ) : ℝ)*((a/(K+1) : ℕ) : ℝ) := by
    have he : (((rows i).map W).sum : ℝ) ≤
        (a : ℝ)+((T-2 : ℕ) : ℝ)*((a/(K+1) : ℕ) : ℝ) := by exact_mod_cast hrow i hi
    simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def] using he
  have hsum : (T : ℝ)*(∑ i ∈ Finset.range L, (W i : ℝ)) ≤
      (L : ℝ)*((a : ℝ)+((T-2 : ℕ) : ℝ)*((a/(K+1) : ℕ) : ℝ)) := by
    rw [← havg (fun i => (W i : ℝ))]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i hi => hrowR i hi))
  have hK0 : 0<(K : ℝ)+1 := by positivity
  have hT0 : 0<(T : ℝ) := by exact_mod_cast (show 0<T by omega)
  have hq : ((a/(K+1) : ℕ) : ℝ) ≤ (a : ℝ)/((K : ℝ)+1) :=
    (le_div_iff₀ hK0).mpr (by exact_mod_cast Nat.div_mul_le_self a (K+1))
  have hT2 : ((T-2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 2
  have hstage :
      ((T-2 : ℕ) : ℝ)*((a/(K+1) : ℕ) : ℝ) ≤ (T : ℝ)*((a : ℝ)/((K : ℝ)+1)) :=
    mul_le_mul hT2 hq (by positivity) hT0.le
  have hla' : (L : ℝ)*(a : ℝ) ≤ (E : ℝ) := by exact_mod_cast hLa
  have hprod := mul_le_mul_of_nonneg_right hla'
    (show 0 ≤ 1 + (T : ℝ)/((K : ℝ)+1) by positivity)
  have hcalc : (T : ℝ)*(∑ i ∈ Finset.range L, (W i : ℝ)) ≤
      (E : ℝ)+(T : ℝ)*((E : ℝ)/((K : ℝ)+1)) := by
    have hnw := hsum.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hstage)
      (show 0 ≤ (L : ℝ) by positivity))
    calc
      _ ≤ (L : ℝ)*((a : ℝ)+(T : ℝ)*((a : ℝ)/((K : ℝ)+1))) := hnw
      _ = (L : ℝ)*(a : ℝ)*(1+(T : ℝ)/((K : ℝ)+1)) := by ring
      _ ≤ (E : ℝ)*(1+(T : ℝ)/((K : ℝ)+1)) := hprod
      _ = _ := by ring
  have hcount : (∑ i ∈ Finset.range L, (W i : ℝ)) ≤
      (E : ℝ)/(T : ℝ)+(E : ℝ)/((K : ℝ)+1) := by
    have he : ((E : ℝ)/(T : ℝ)+(E : ℝ)/((K : ℝ)+1))*(T : ℝ) =
        (E : ℝ)+(T : ℝ)*((E : ℝ)/((K : ℝ)+1)) := by
      rw [add_mul, div_mul_cancel₀ _ hT0.ne', mul_comm ((E : ℝ)/((K : ℝ)+1)) _]
    have H : (∑ i ∈ Finset.range L, (W i : ℝ))*(T : ℝ) ≤
        ((E : ℝ)/(T : ℝ)+(E : ℝ)/((K : ℝ)+1))*(T : ℝ) := by
      rw [he, mul_comm _ (T : ℝ)]
      exact hcalc
    exact le_of_mul_le_mul_right H hT0
  rw [hsplit, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  linarith only [hcount]

/-- The shrinking-positive-multiplicity case of a true semigroup profile.
This follows from bounded-arity finite rows with arbitrarily many ordinary
layers; no integration or assumed positive limiting modulus is used. -/
theorem shrinking_multiplicity_profile_bound
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n a : ℕ → ℕ) (T : ℕ) (hT : 2≤T)
    {N C : ℝ} (hC : 0≤C) (hTC : (T : ℝ)*C < 2*N)
    (hA : Tendsto (fun i => (a i : ℝ)/scale i) atTop (𝓝 0))
    (hN : Tendsto (fun i => (n i : ℝ)/scale i) atTop (𝓝 N))
    (hn : ∀ᶠ i in atTop, n i ∉ S i)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ i in atTop, d ∣ n i)
    (hactual : ∀ᶠ i in atTop, 0<a i ∧ a i ∈ S i ∧ ∀ x ∈ S i, 0<x → a i≤x) :
    F C ≤ C/(T : ℝ) := by
  let E (i : ℕ) := ⌊C*scale i⌋₊
  have hE : Tendsto (fun i => (E i : ℝ)/scale i) atTop (𝓝 C) :=
    tendsto_floor_mul_div scale p.scaleTop C hC
  have hE' := p.moving E C hE
  have hb := ((hE.const_mul (T : ℝ)).add (hA.const_mul (2*(T : ℝ)+1)))
  rw [mul_zero, add_zero] at hb
  have hphys := hb.eventually_lt (hN.const_mul 2) hTC
  have hpos := p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))
  have hinv : Tendsto (fun i => 1/scale i) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp p.scaleTop
  have hfix (K : ℕ) : F C ≤ C/(T : ℝ)+C/((K : ℝ)+1) := by
    have hRHS := (hinv.add (hE.div_const (T : ℝ))).add (hE.div_const ((K : ℝ)+1))
    rw [zero_add] at hRHS
    apply le_of_tendsto_of_tendsto hE' hRHS
    filter_upwards [hphys,hpos,hn,hactual,smallK_dvd_eventually n hdeep K] with
      i hi his hini hac hdi
    have hr : ((T : ℝ)*(E i : ℝ)+(2*(T : ℝ)+1)*(a i : ℝ))/scale i <
        (2*(n i : ℝ))/scale i := by simpa only [add_div,mul_div_assoc] using hi
    have hbudget : T*E i+(2*T+1)*a i<2*n i := by
      exact_mod_cast (div_lt_div_iff_of_pos_right his).mp hr
    have h := div_le_div_of_nonneg_right
      (balanced_finite_small_multiplicity_count (S i) hac.1 hac.2.1 hac.2.2
        (n i) (E i) T K hini hT hbudget hdi) his.le
    calc
      ((closedPrefix (S i) (E i)).card : ℝ)/scale i ≤
          (1+(E i : ℝ)/(T : ℝ)+(E i : ℝ)/((K : ℝ)+1))/scale i := h
      _ = 1/scale i + ((E i : ℝ)/scale i)/(T : ℝ) +
          ((E i : ℝ)/scale i)/((K : ℝ)+1) := by ring
  have ht : Tendsto (fun K : ℕ => C/((K : ℝ)+1)) atTop (𝓝 0) := by
    have H : Tendsto (fun K : ℕ => (K : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp H).const_mul C
  have hf := (tendsto_const_nhds (x := C/(T : ℝ))).add ht
  rw [add_zero] at hf
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hf (Eventually.of_forall hfix)

end JSP000299
