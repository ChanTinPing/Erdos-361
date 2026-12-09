import JSP000299.S8.FivePhaseRows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem five_phase_cell2 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hg : q.g=1) (hk : q.k=2) (hA0 : 32/39≤A) (hA1 : A≤59/70)
    (hT : TrueAperyModulus F targetR A) (hW : fiveW A<F (capR-4*A))
    (hz : ∀ t≤A,F t=0) (hSL₀ : fiveSpanLo A q.k≤q.B-A)
    (hSU₀ : q.B-A≤fiveSpanHi A q.k)
    (ha : (32/39:ℝ)≤A) (hb : A≤(93/112:ℝ)) : F capR≤1 := by
  have hX := fiveZ_objective hz hA0
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have hApos : 0<A := by linarith only [hA0]
  have hNon (i : ℕ) : 0≤fiveZ F A i := by
    unfold fiveZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hApos.le))
  have hSL : (4:ℝ)+(-19/4:ℝ)*A≤q.B-A := by
    rw [hk] at hSL₀
    unfold fiveSpanLo at hSL₀
    have H := (le_max_right _ _).trans hSL₀
    norm_num [fiveW] at H; linarith only [H]
  have hSU : q.B-A≤(59/14:ℝ)+(-5:ℝ)*A := by
    rw [hk] at hSU₀
    unfold fiveSpanHi at hSU₀
    have H := hSU₀.trans (min_le_left _ _)
    norm_num [fiveW,capR] at H; linarith only [H]
  have H1 : fiveZ F A 0+fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16-fiveZ F A 1-fiveZ F A 5-fiveZ F A 9-fiveZ F A 13≤(27/182:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (1795/448:ℝ) (59/14:ℝ) [((1795/448:ℝ),(370/91:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-8:ℝ)) (b:=(57/4:ℝ)) (u:=(1795/448:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(370/91:ℝ)) (b:=(0:ℝ)) (u:=(-6/7:ℝ)) (v:=(6:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (1795/448:ℝ)≤fiveTime A 1 := by
      have H := affine_le_on_real_cell (a:=(1795/448:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-1/4:ℝ)) ha hb (by norm_num) (by norm_num)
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
  have H2 : fiveZ F A 1+fiveZ F A 5+fiveZ F A 9+fiveZ F A 13-fiveZ F A 2-fiveZ F A 6-fiveZ F A 10-fiveZ F A 14≤(15/448:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (851/224:ℝ) (2189/546:ℝ) [((1717/448:ℝ),(2189/546:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-8:ℝ)) (b:=(57/4:ℝ)) (u:=(1717/448:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(2189/546:ℝ)) (b:=(0:ℝ)) (u:=(-6/7:ℝ)) (v:=(6:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (851/224:ℝ)≤fiveTime A 2 := by
      have H := affine_le_on_real_cell (a:=(851/224:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-1/2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 1≤(2189/546:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1/4:ℝ)) (u:=(2189/546:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 1+fiveZ F A 5+fiveZ F A 9+fiveZ F A 13-fiveZ F A 2-fiveZ F A 6-fiveZ F A 10-fiveZ F A 14=F (fiveTime A 1)-F (fiveTime A 2) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 18 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H3 : fiveZ F A 5+fiveZ F A 9+fiveZ F A 13-fiveZ F A 6-fiveZ F A 10-fiveZ F A 14≤(0:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (95/32:ℝ) (1741/546:ℝ) [((95/32:ℝ),(1741/546:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-12:ℝ)) (b:=(18:ℝ)) (u:=(95/32:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(1741/546:ℝ)) (b:=(0:ℝ)) (u:=(-6/7:ℝ)) (v:=(5:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (95/32:ℝ)≤fiveTime A 6 := by
      have H := affine_le_on_real_cell (a:=(95/32:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3/2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 5≤(1741/546:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-5/4:ℝ)) (u:=(1741/546:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 5+fiveZ F A 9+fiveZ F A 13-fiveZ F A 6-fiveZ F A 10-fiveZ F A 14=F (fiveTime A 5)-F (fiveTime A 6) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 17 (by decide),five_time_zero hz hA0 18 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H4 : fiveZ F A 10≤fiveZ F A 9 := by
    apply hT.monotone
    norm_num [fiveTime]; linarith only [hApos]
  have H5 : fiveZ F A 10+fiveZ F A 14-fiveZ F A 11-fiveZ F A 15≤(159/5824:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (865/448:ℝ) (1181/546:ℝ) [((865/448:ℝ),(185/91:ℝ)),((923/448:ℝ),(1181/546:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-4:ℝ)) (b:=(57/8:ℝ)) (u:=(865/448:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(185/91:ℝ)) (b:=(0:ℝ)) (u:=(-3/7:ℝ)) (v:=(3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 9 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-16:ℝ)) (b:=(87/4:ℝ)) (u:=(923/448:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(1181/546:ℝ)) (b:=(0:ℝ)) (u:=(-6/7:ℝ)) (v:=(4:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (865/448:ℝ)≤fiveTime A 11 := by
      have H := affine_le_on_real_cell (a:=(865/448:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-11/4:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 10≤(1181/546:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-5/2:ℝ)) (u:=(1181/546:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 10+fiveZ F A 14-fiveZ F A 11-fiveZ F A 15=F (fiveTime A 10)-F (fiveTime A 11) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 18 (by decide),five_time_zero hz hA0 19 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H6 : fiveZ F A 14≤fiveZ F A 13 := by
    apply hT.monotone
    norm_num [fiveTime]; linarith only [hApos]
  have H7 : fiveZ F A 15-fiveZ F A 16≤(2943/81536:ℝ) := by
    have HW := profile_mass_after_constant_windows F hu (25/28:ℝ) (207/182:ℝ) [((727/784:ℝ),(594/637:ℝ)),((837/896:ℝ),(779/819:ℝ)),((779/819:ℝ),(1334/1365:ℝ)),((1334/1365:ℝ),(185/182:ℝ)),((185/182:ℝ),(886/819:ℝ)),((886/819:ℝ),(207/182:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 4 7
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(4/7:ℝ)) (b:=(3/7:ℝ)) (u:=(727/784:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(594/637:ℝ)) (b:=(0:ℝ)) (u:=(-6/49:ℝ)) (v:=(9/7:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 5 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(0:ℝ)) (b:=(9/8:ℝ)) (u:=(837/896:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(779/819:ℝ)) (b:=(0:ℝ)) (u:=(-1/7:ℝ)) (v:=(4/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 6 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-4/5:ℝ)) (b:=(21/10:ℝ)) (u:=(779/819:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(1334/1365:ℝ)) (b:=(0:ℝ)) (u:=(-6/35:ℝ)) (v:=(7/5:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 7 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-2:ℝ)) (b:=(57/16:ℝ)) (u:=(1334/1365:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(185/182:ℝ)) (b:=(0:ℝ)) (u:=(-3/14:ℝ)) (v:=(3/2:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 8 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-4:ℝ)) (b:=(6:ℝ)) (u:=(185/182:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(886/819:ℝ)) (b:=(0:ℝ)) (u:=(-2/7:ℝ)) (v:=(5/3:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
        · apply five_closed_absent q hg 2 hk (by decide) hA0 hA1 hW _ _ hSL hSU 9 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have H := affine_le_on_real_cell (a:=(-8:ℝ)) (b:=(87/8:ℝ)) (u:=(886/819:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H]
          · have H := affine_le_on_real_cell (a:=(207/182:ℝ)) (b:=(0:ℝ)) (u:=(-3/7:ℝ)) (v:=(2:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num [fiveW]; linarith only [H])
    have hleft : (25/28:ℝ)≤fiveTime A 16 := by
      have H := affine_le_on_real_cell (a:=(25/28:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-4:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hright : fiveTime A 15≤(207/182:ℝ) := by
      have H := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-15/4:ℝ)) (u:=(207/182:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fiveTime,capR] <;> linarith only [H]
    have hTel : fiveZ F A 15-fiveZ F A 16=F (fiveTime A 15)-F (fiveTime A 16) := by
      simp only [fiveZ_delta,Nat.reduceAdd]
      rw [five_time_zero hz hA0 19 (by decide),five_time_zero hz hA0 20 (by decide)]
      ring_nf
    rw [hTel]
    have h1 := hm hleft
    have h2 := hm hright
    norm_num at HW
    linarith only [HW,h1,h2]
  have H8 := fiveZ_growth q hApos 11 11 1
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha])
    (by norm_num [fiveTime,capR,targetR]; linarith only [hApos])
  have H9 := fiveZ_growth q hApos 11 15 5
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR] <;> linarith only [ha])
    (by norm_num [fiveTime,capR,targetR]; linarith only [hApos])
  have H10 := fiveZ_window F A hT [(1,1),(1,2),(1,6)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H10
  have H11 := fiveZ_window F A hT [(3,6),(2,16)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [fiveTime,capR] <;> linarith only [ha,hb])
    (by norm_num [fiveTime,capR,targetR]; linarith only [ha])
  norm_num at H11
  linarith only [hX,ha,hb,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11]

end JSP000299.S8
