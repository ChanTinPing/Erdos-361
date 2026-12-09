import JSP000299.S8.AperyBinaryGrowth
import JSP000299.RepeatedEndpointLimit
import JSP000299.Certificates.CentralRealization

open Filter Topology

namespace JSP000299.Certificates

/-- Two-term sublevel growth telescopes through true nonnegative threshold
sums. Every partial sum stays below the same missing physical target. -/
theorem realized_apery_list_growth
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {N A : ℝ}
    (hA0 : 0≤A)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hMono : Monotone (aperyMass F A)) (ts : List ℝ) {w : ℝ}
    (ht : ∀ t∈ts,0≤t) (hw0 : 0≤w) (hw : ts.sum≤w) (hwN : w<N) :
    (ts.map (aperyMass F A)).sum≤aperyMass F A w := by
  have sum_nonneg (l : List ℝ) (h : ∀ t∈l, 0≤t) : 0≤l.sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      exact add_nonneg (h t (by simp)) (ih (fun u hu => h u (by simp [hu])))
  have step : (ts.map (aperyMass F A)).sum ≤ aperyMass F A ts.sum := by
    have tsN := hw.trans_lt hwN
    clear hw hw0 hwN w
    induction ts with
    | nil =>
      simp only [List.map_nil,List.sum_nil,aperyMass,zero_sub]
      rw [p.vanish _ le_rfl,p.vanish _ (by linarith only [hA0]),sub_zero]
    | cons t ts ih =>
      have ht0 : 0≤t := ht _ (by simp)
      have hts0 : ∀ u∈ts, 0≤u := fun u hu => ht u (by simp [hu])
      have hS := sum_nonneg ts hts0
      have hSum : t+ts.sum<N := tsN
      have htsN : ts.sum<N := by linarith only [hSum,ht0]
      have hg := JSP000299.realized_apery_binary_growth p n a hn hd ha0 ha hN hA ht0 hS le_rfl hSum
      exact (add_le_add (le_refl _) (ih hts0 htsN)).trans hg
  exact step.trans (hMono hw)

/-- The endpoint rule comes from a repeated sum of actual selected integers
plus exactly j copies of the genuine least positive element. -/
theorem realized_shifted_apery_endpoint
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {N A V : ℝ}
    (hA0 : 0<A) (hAV : A≤V)
    (hn : ∀ᶠ i in atTop,n i∉S i) (ha0 : ∀ᶠ i in atTop,0<a i)
    (ha : ∀ᶠ i in atTop,a i∈S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hZero : F A=0) (hNonneg : ∀ t, 0≤F t)
    (j k : ℕ) (hk : 2≤k) :
    aperyMass F A V ≤ max ((N-(j:ℝ)*A)/(k:ℝ)-A) (V-(N-(j:ℝ)*A)/(k:ℝ)) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  rcases lt_or_eq_of_le hAV with hLT|hEQ
  · let v (i : ℕ) := ⌊V*r i⌋₊
    let u (i : ℕ) := j*a i
    have hv := JSP000299.tendsto_floor_mul_div r p.scaleTop V (hA0.le.trans hAV)
    have hU : Tendsto (fun i => (u i:ℝ)/r i) atTop (𝓝 ((j:ℝ)*A)) := by
      simpa only [u,Nat.cast_mul,mul_div_assoc] using hA.const_mul (j:ℝ)
    have hmem : ∀ᶠ i in atTop, u i∈S i :=
      ha.mono (fun i hi => by simpa only [u,Nat.nsmul_eq_mul] using (S i).nsmul_mem hi j)
    have hav : ∀ᶠ i in atTop, a i≤v i := by
      filter_upwards [hA.eventually_lt hv hLT, p.scaleTop.eventually (eventually_gt_atTop (0:ℝ))] with i h hr
      exact_mod_cast ((div_lt_div_iff_of_pos_right hr).1 h).le
    have h := JSP000299.repeated_profile_endpoint_bound p a v n u k hk ha0 hav hn hmem hA hv hN hU
    have hab := div_le_div_of_nonneg_right h hk0.le
    have hcut : aperyMass F A V ≤ F V-F A := by
      unfold aperyMass
      rw [hZero,sub_zero]
      linarith only [hNonneg (V-A)]
    apply hcut.trans
    calc
      F V-F A ≤ max (N-(j:ℝ)*A-(k:ℝ)*A) ((k:ℝ)*V-(N-(j:ℝ)*A))/(k:ℝ) := by
        simpa only [mul_div_cancel_left₀ _ hk0.ne'] using hab
      _ = _ := by
        have hm : Monotone (fun x : ℝ => x/(k:ℝ)) :=
          fun _ _ ht => div_le_div_of_nonneg_right ht hk0.le
        rw [hm.map_max]
        congr 1 <;> rw [sub_div] <;> field_simp
  · subst V
    have hz : aperyMass F A A=0 := by
      unfold aperyMass
      rw [sub_self,hZero,p.vanish 0 le_rfl,sub_zero]
    rw [hz]
    rcases le_total A ((N-(j:ℝ)*A)/(k:ℝ)) with h|h
    · exact (sub_nonneg.mpr h).trans (le_max_left _ _)
    · exact (sub_nonneg.mpr h).trans (le_max_right _ _)

end JSP000299.Certificates
