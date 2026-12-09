import JSP000299.SmallCrossingLower

open Filter Topology
namespace JSP000299

/-- Original distinct-subset lower bound from any clipped strict band
(n/(m+1),n/m), for every cap and every sufficiently large integer target. -/
theorem eventually_density_lower_by_open_band (m : ℕ) (hm : 0 < m)
    (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, min c (1/(m:ℝ))-1/((m:ℝ)+1)-ε ≤ density c n := by
  have hnatTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hnatTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hinv.eventually (gt_mem_nhds hε)] with n hn hnε
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let L := n/(m+1)+1
  let V := (n-1)/m
  let E := ⌊c*(n : ℝ)⌋₊
  let U := min V E
  let P := Finset.Icc L U
  have hVlo : (n : ℝ)/(m : ℝ)-1 ≤ (V : ℝ) := by
    have h := Nat.mod_add_div (n-1) m
    have hrem := Nat.mod_lt (n-1) hm
    have hh : n ≤ V*m+m := by
      dsimp only [V]
      rw [Nat.mul_comm ((n-1)/m) m]
      omega
    have hhR : (n : ℝ) ≤ (V : ℝ)*(m : ℝ)+(m : ℝ) := by exact_mod_cast hh
    have H : (n : ℝ)/(m:ℝ) ≤ (V:ℝ)+1 :=
      (div_le_iff₀ hmR).2 (by rw [add_mul,one_mul]; exact hhR)
    linarith
  have hElo : c*(n:ℝ)-1 ≤ (E:ℝ) := by
    have h := Nat.lt_floor_add_one (c*(n:ℝ))
    linarith
  let b := min c (1/(m:ℝ))
  have hbV : b*(n:ℝ) - 1 ≤ (V:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right c (1/(m:ℝ))) hnR.le
    have he : 1/(m:ℝ)*(n:ℝ) = (n:ℝ)/(m:ℝ) := by ring
    rw [he] at h
    linarith only [h,hVlo]
  have hbE : b*(n:ℝ) - 1 ≤ (E:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (min_le_left c (1/(m:ℝ))) hnR.le
    linarith only [h,hElo]
  have hUlo : b*(n:ℝ)-1 ≤ (U:ℝ) := by
    change _ ≤ ((min V E : ℕ):ℝ)
    push_cast
    exact le_min hbV hbE
  have hLup : (L : ℝ) ≤ (n : ℝ)/((m : ℝ)+1)+1 := by
    have hm1 : 0 < (m : ℝ)+1 := by positivity
    have hh : ((n/(m+1) : ℕ) : ℝ) ≤ (n : ℝ)/((m : ℝ)+1) :=
      (le_div_iff₀ hm1).2 (by exact_mod_cast Nat.div_mul_le_self n (m+1))
    exact_mod_cast add_le_add hh (le_rfl (a:=(1:ℝ)))
  have hUE : U ≤ E := min_le_right _ _
  have hPcap : P⊆Finset.Icc 1 E := by
    intro x hx
    have hh := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le (n/(m+1)))).trans hh.1, hh.2.trans hUE⟩
  have hPS : ∀ x∈P, x∈intervalMonoid n m := by
    intro x hx
    exact intervalMonoid_mem_iff_list.mpr ⟨[x],
      fun y hy => by
        have e := List.mem_singleton.mp hy
        subst y
        exact (mem_openGenerators_iff_bounds hn hm).mpr ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans (min_le_left _ _)⟩,
      by simp⟩
  have havoid := avoids_of_subset_submonoid n (intervalMonoid n m)
    (target_not_mem_intervalMonoid hn) P hPS
  have hb := extremum_ge_card P hPcap havoid
  have hc : (U : ℝ)+1-(L : ℝ) ≤ (P.card : ℝ) := by
    change _ ≤ ((Finset.Icc L U).card : ℝ)
    rw [Nat.card_Icc]
    by_cases h : L ≤ U+1
    · rw [Nat.cast_sub h]; push_cast; rfl
    · have hR : (U : ℝ)+1 ≤ (L : ℝ) := by exact_mod_cast (show U+1 ≤ L by omega)
      have H : 0 ≤ ((U+1-L : ℕ) : ℝ) := by positivity
      linarith
  have he : b*(n:ℝ)-(n : ℝ)/((m : ℝ)+1) =
      (b-1/((m:ℝ)+1))*(n : ℝ) := by ring
  have hfinal : (b-1/((m:ℝ)+1))*(n : ℝ)-1 ≤ (extremum E n : ℝ) := by
    have h' : (P.card : ℝ) ≤ (extremum E n : ℝ) := by exact_mod_cast hb
    linarith only [hUlo,hLup,hc,he,h']
  change b-1/((m:ℝ)+1)-ε ≤ (extremum E n : ℝ)/(n : ℝ)
  apply (le_div_iff₀ hnR).2
  have hh := (div_lt_iff₀ hnR).1 hnε
  nlinarith only [hfinal,hh]

end JSP000299
