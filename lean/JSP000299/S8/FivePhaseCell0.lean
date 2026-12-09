import JSP000299.S8.FivePhaseRows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem five_phase_cell0 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hg : q.g=1) (hk : q.k=1) (hA0 : 32/39≤A) (hA1 : A≤59/70)
    (hT : TrueAperyModulus F targetR A) (hW : fiveW A<F (capR-4*A))
    (hz : ∀ t≤A,F t=0) (hSL₀ : fiveSpanLo A q.k≤q.B-A)
    (hSU₀ : q.B-A≤fiveSpanHi A q.k)
    (ha : (75/91:ℝ)≤A) (hb : A≤(1740/2093:ℝ)) : F capR≤1 := by
  have hX := fiveZ_objective hz hA0
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have hApos : 0<A := by linarith only [hA0]
  have hNon (i : ℕ) : 0≤fiveZ F A i := by
    unfold fiveZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hApos.le))
  have hSL : (6:ℝ)+(-43/6:ℝ)*A≤q.B-A := by
    rw [hk] at hSL₀
    unfold fiveSpanLo at hSL₀
    have H := (le_max_right _ _).trans hSL₀
    norm_num [fiveW] at H; linarith only [H]
  have hSU : q.B-A≤(59/14:ℝ)+(-5:ℝ)*A := by
    rw [hk] at hSU₀
    unfold fiveSpanHi at hSU₀
    have H := hSU₀.trans (min_le_left _ _)
    norm_num [fiveW,capR] at H; linarith only [H]
  have H1 : fiveZ F A 0+fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16-fiveZ F A 1-fiveZ F A 5-fiveZ F A 9-fiveZ F A 13≤(17/182:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (16771/4186:ℝ) (59/14:ℝ) [((16771/4186:ℝ),(375/91:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-22:ℝ)) (b:=(187/6:ℝ)) (u:=(16771/4186:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(375/91:ℝ)) (b:=(0:ℝ)) (u:=(25/7:ℝ)) (v:=(2/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (16771/4186:ℝ)≤fiveTime A 1 := by
      have H := affine_le_on_real_cell (a:=(16771/4186:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-1/4:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 0≤(59/14:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 0+fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16-fiveZ F A 1-fiveZ F A 5-fiveZ F A 9-fiveZ F A 13=F (fiveTime A 0)-F (fiveTime A 1) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 20 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H2 : fiveZ F A 9+fiveZ F A 13-fiveZ F A 10-fiveZ F A 14≤(5/182:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (8941/4186:ℝ) (859/364:ℝ) [((4528/2093:ℝ),(859/364:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 9 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-34:ℝ)) (b:=(87/2:ℝ)) (u:=(4528/2093:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(859/364:ℝ)) (b:=(0:ℝ)) (u:=(25/7:ℝ)) (v:=(-4/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (8941/4186:ℝ)≤fiveTime A 10 := by
      have H := affine_le_on_real_cell (a:=(8941/4186:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-5/2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 9≤(859/364:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-9/4:ℝ)) (u:=(859/364:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 9+fiveZ F A 13-fiveZ F A 10-fiveZ F A 14=F (fiveTime A 9)-F (fiveTime A 10) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 18 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H3 := fiveZ_growth q hApos 10 14 3
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha])
    (by norm_num [fiveTime,capR,targetR]; linarith only [hApos])
  have H4 := fiveZ_window F A hT [(1,1),(1,3),(1,5)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H4
  linarith only [hX,ha,hb,H1,H2,H3,H4]

end JSP000299.S8
