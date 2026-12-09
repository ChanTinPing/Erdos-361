import JSP000299.S8.FivePhaseRows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem five_phase_cell1 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hg : q.g=1) (hk : q.k=1) (hA0 : 32/39≤A) (hA1 : A≤59/70)
    (hT : TrueAperyModulus F targetR A) (hW : fiveW A<F (capR-4*A))
    (hz : ∀ t≤A,F t=0) (hSL₀ : fiveSpanLo A q.k≤q.B-A)
    (hSU₀ : q.B-A≤fiveSpanHi A q.k)
    (ha : (1740/2093:ℝ)≤A) (hb : A≤(135/161:ℝ)) : F capR≤1 := by
  have hX := fiveZ_objective hz hA0
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have hApos : 0<A := by linarith only [hA0]
  have hNon (i : ℕ) : 0≤fiveZ F A i := by
    unfold fiveZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hApos.le))
  have hSL : (1:ℝ)+(-7/6:ℝ)*A≤q.B-A := by
    rw [hk] at hSL₀
    unfold fiveSpanLo at hSL₀
    have H := (le_max_left _ _).trans hSL₀
    norm_num [fiveW] at H; linarith only [H]
  have hSU : q.B-A≤(59/14:ℝ)+(-5:ℝ)*A := by
    rw [hk] at hSU₀
    unfold fiveSpanHi at hSU₀
    have H := hSU₀.trans (min_le_left _ _)
    norm_num [fiveW,capR] at H; linarith only [H]
  have H1 : fiveZ F A 3≤fiveZ F A 2 := by
    apply hT.monotone
    norm_num [fiveTime]; linarith only [hApos]
  have H2 : fiveZ F A 4≤fiveZ F A 3 := by
    apply hT.monotone
    norm_num [fiveTime]; linarith only [hApos]
  have H3 : fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16-fiveZ F A 5-fiveZ F A 9-fiveZ F A 13≤(153/2093:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (2039/644:ℝ) (2023/598:ℝ) [((2039/644:ℝ),(530/161:ℝ)),((530/161:ℝ),(13855/4186:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(4/3:ℝ)) (u:=(2039/644:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(530/161:ℝ)) (b:=(0:ℝ)) (u:=(25/7:ℝ)) (v:=(-1/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(1/3:ℝ)) (u:=(530/161:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(13855/4186:ℝ)) (b:=(0:ℝ)) (u:=(25/14:ℝ)) (v:=(11/6:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (2039/644:ℝ)≤fiveTime A 5 := by
      have H := affine_le_on_real_cell (a:=(2039/644:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-5/4:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 4≤(2023/598:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(2023/598:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16-fiveZ F A 5-fiveZ F A 9-fiveZ F A 13=F (fiveTime A 4)-F (fiveTime A 5) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 20 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H4 : fiveZ F A 13-fiveZ F A 14≤(3533/62790:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (206/161:ℝ) (487/322:ℝ) [((1056/805:ℝ),(2771/2093:ℝ)),((61/46:ℝ),(8635/6279:ℝ)),((1333/966:ℝ),(17335/12558:ℝ)),((225/161:ℝ),(487/322:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(2/15:ℝ)) (u:=(1056/805:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(2771/2093:ℝ)) (b:=(0:ℝ)) (u:=(5/7:ℝ)) (v:=(11/15:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(1:ℝ)) (b:=(7/18:ℝ)) (u:=(61/46:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(8635/6279:ℝ)) (b:=(0:ℝ)) (u:=(25/21:ℝ)) (v:=(2/9:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 2 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(1/18:ℝ)) (u:=(1333/966:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(17335/12558:ℝ)) (b:=(0:ℝ)) (u:=(25/42:ℝ)) (v:=(17/18:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 1 hk (by decide) hA0 hA1 hW _ _ hSL hSU 10 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(0:ℝ)) (b:=(5/3:ℝ)) (u:=(225/161:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(487/322:ℝ)) (b:=(0:ℝ)) (u:=(25/7:ℝ)) (v:=(-7/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (206/161:ℝ)≤fiveTime A 14 := by
      have H := affine_le_on_real_cell (a:=(206/161:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-7/2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 13≤(487/322:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-13/4:ℝ)) (u:=(487/322:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 13-fiveZ F A 14=F (fiveTime A 13)-F (fiveTime A 14) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 18 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H5 := fiveZ_one_span q hz hA0 hA1
  norm_num [capR] at H5
  have H6 := fiveZ_growth q hApos 8 13 0
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha])
    (by norm_num [fiveTime,capR,targetR] <;> linarith only [hApos])
  have H7 := fiveZ_growth q hApos 9 12 0
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha])
    (by norm_num [fiveTime,capR,targetR] <;> linarith only [hApos])
  have H8 := fiveZ_window F A hT [(2,2),(1,5)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H8
  have H9 := fiveZ_window F A hT [(3,5),(1,14)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H9
  have H10 := fiveZ_window F A hT [(1,5),(5,13)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H10
  have H11 := fiveZ_window F A hT [(2,0),(1,9)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H11
  linarith only [hX,ha,hb,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11]

end JSP000299.S8
