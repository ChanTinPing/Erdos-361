import JSP000299.S8.FourOneWindows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem four_one_cell0 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (251/252:ℝ)≤A) (hb : A≤(10481/10416:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(1,0),(3,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_row F A hT hA0 hz [(1,2),(7,3)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H1
  have H2 := four_slice_three_endpoint q hz hA0 hA2
  have H3 : fourSlice F A 0+fourSlice F A 1≤(702683/1093680:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (11467/5208:ℝ) (59/14:ℝ) [((5629/2520:ℝ),(17606/7595:ℝ)),((17606/7595:ℝ),(900797/364560:ℝ)),((900797/364560:ℝ),(266981/91140:ℝ)),((266981/91140:ℝ),(2168429/729120:ℝ)),((5629/1680:ℝ),(26409/7595:ℝ)),((26409/7595:ℝ),(478253/121520:ℝ)),((478253/121520:ℝ),(2902099/729120:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(5629/2520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(17606/7595:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(17606/7595:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(900797/364560:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(900797/364560:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(266981/91140:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(266981/91140:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2168429/729120:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/2:ℝ)) (b:=(-3/20:ℝ)) (u:=(5629/1680:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(26409/7595:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-48/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-3/5:ℝ)) (u:=(26409/7595:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(478253/121520:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-201/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-1/10:ℝ)) (u:=(478253/121520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2902099/729120:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-61/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (11467/5208:ℝ)≤fourTime A 2 := by
      have ht := affine_le_on_real_cell (a:=(11467/5208:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 0≤(59/14:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  have H4 : fourSlice F A 1≤(120805/437472:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (11467/5208:ℝ) (811/252:ℝ) [((5629/2520:ℝ),(17606/7595:ℝ)),((17606/7595:ℝ),(900797/364560:ℝ)),((900797/364560:ℝ),(266981/91140:ℝ)),((266981/91140:ℝ),(2168429/729120:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(5629/2520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(17606/7595:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(17606/7595:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(900797/364560:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(900797/364560:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(266981/91140:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(266981/91140:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2168429/729120:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (11467/5208:ℝ)≤fourTime A 2 := by
      have ht := affine_le_on_real_cell (a:=(11467/5208:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 1≤(811/252:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(811/252:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H3,H4]

theorem four_one_cell1 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (10481/10416:ℝ)≤A) (hb : A≤(63205/62496:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_three_endpoint q hz hA0 hA2
  have H2 : fourSlice F A 0+fourSlice F A 1+fourSlice F A 2≤(1518611/1749888:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (24587/20832:ℝ) (59/14:ℝ) [((24587/20832:ℝ),(2593757/2187360:ℝ)),((2593757/2187360:ℝ),(1075661/874944:ℝ)),((1075661/874944:ℝ),(569629/437472:ℝ)),((569629/437472:ℝ),(316613/218736:ℝ)),((316613/218736:ℝ),(824017/437472:ℝ)),((824017/437472:ℝ),(569629/291648:ℝ)),((569629/291648:ℝ),(2593757/1312416:ℝ)),((2593757/1312416:ℝ),(3478627/1749888:ℝ)),((232559/104160:ℝ),(31627/13671:ℝ)),((31627/13671:ℝ),(1075661/437472:ℝ)),((1075661/437472:ℝ),(316613/109368:ℝ)),((316613/109368:ℝ),(2593757/874944:ℝ)),((232559/69440:ℝ),(31627/9114:ℝ)),((31627/9114:ℝ),(569629/145824:ℝ)),((569629/145824:ℝ),(3478627/874944:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(24587/20832:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2593757/2187360:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(2593757/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1075661/874944:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(1075661/874944:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(569629/437472:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(569629/437472:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(316613/218736:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(316613/218736:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(824017/437472:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(824017/437472:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(569629/291648:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(569629/291648:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2593757/1312416:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(2593757/1312416:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3478627/1749888:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(232559/104160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(31627/13671:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(31627/13671:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1075661/437472:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(1075661/437472:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(316613/109368:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(316613/109368:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2593757/874944:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/2:ℝ)) (b:=(-3/20:ℝ)) (u:=(232559/69440:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(31627/9114:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-48/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-3/5:ℝ)) (u:=(31627/9114:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(569629/145824:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-201/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-1/10:ℝ)) (u:=(569629/145824:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3478627/874944:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-61/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (24587/20832:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(24587/20832:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 0≤(59/14:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H2]

theorem four_one_cell2 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (63205/62496:ℝ)≤A) (hb : A≤(14081/13888:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_three_endpoint q hz hA0 hA2
  have H2 : fourSlice F A 0+fourSlice F A 1+fourSlice F A 2≤(15432511/17498880:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (16285/13888:ℝ) (59/14:ℝ) [((16285/13888:ℝ),(2877309/2430400:ℝ)),((2877309/2430400:ℝ),(1192237/972160:ℝ)),((1192237/972160:ℝ),(1891639/1458240:ℝ)),((1891639/1458240:ℝ),(349701/243040:ℝ)),((349701/243040:ℝ),(905969/486080:ℝ)),((905969/486080:ℝ),(1891639/972160:ℝ)),((1891639/972160:ℝ),(959103/486080:ℝ)),((959103/486080:ℝ),(3862979/1944320:ℝ)),((279007/124992:ℝ),(105317/45570:ℝ)),((105317/45570:ℝ),(1192237/486080:ℝ)),((1192237/486080:ℝ),(349701/121520:ℝ)),((349701/121520:ℝ),(2877309/972160:ℝ)),((279007/83328:ℝ),(105317/30380:ℝ)),((105317/30380:ℝ),(1891639/486080:ℝ)),((487327/124992:ℝ),(3862979/972160:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(16285/13888:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2877309/2430400:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(2877309/2430400:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1192237/972160:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(1192237/972160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1891639/1458240:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(1891639/1458240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(349701/243040:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(349701/243040:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(905969/486080:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(905969/486080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1891639/972160:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(1891639/972160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(959103/486080:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(959103/486080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3862979/1944320:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(279007/124992:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(105317/45570:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(105317/45570:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1192237/486080:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(1192237/486080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(349701/121520:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(349701/121520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2877309/972160:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/2:ℝ)) (b:=(-3/20:ℝ)) (u:=(279007/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(105317/30380:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-48/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-3/5:ℝ)) (u:=(105317/30380:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1891639/486080:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-201/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4:ℝ)) (b:=(-1/10:ℝ)) (u:=(487327/124992:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3862979/972160:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-61/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (16285/13888:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(16285/13888:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 0≤(59/14:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H2]

theorem four_one_cell3 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (14081/13888:ℝ)≤A) (hb : A≤(15881/15624:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(2,0),(1,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_three_endpoint q hz hA0 hA2
  have H3 : fourSlice F A 1≤(517991/1749888:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (17041/7812:ℝ) (44447/13888:ℝ) [((929917/416640:ℝ),(157816/68355:ℝ)),((157816/68355:ℝ),(1337957/546840:ℝ)),((1337957/546840:ℝ),(391061/136710:ℝ)),((391061/136710:ℝ),(3231749/1093680:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(929917/416640:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(157816/68355:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(157816/68355:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1337957/546840:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(1337957/546840:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(391061/136710:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(391061/136710:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3231749/1093680:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (17041/7812:ℝ)≤fourTime A 2 := by
      have ht := affine_le_on_real_cell (a:=(17041/7812:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 1≤(44447/13888:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(44447/13888:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  have H4 : fourSlice F A 1+fourSlice F A 2≤(4302199/8749440:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (6067/5208:ℝ) (44447/13888:ℝ) [((6067/5208:ℝ),(3231749/2734200:ℝ)),((3231749/2734200:ℝ),(1337957/1093680:ℝ)),((1337957/1093680:ℝ),(706693/546840:ℝ)),((706693/546840:ℝ),(391061/273420:ℝ)),((391061/273420:ℝ),(1008409/546840:ℝ)),((1008409/546840:ℝ),(706693/364560:ℝ)),((706693/364560:ℝ),(3231749/1640520:ℝ)),((3231749/1640520:ℝ),(4343419/2187360:ℝ)),((929917/416640:ℝ),(157816/68355:ℝ)),((157816/68355:ℝ),(1337957/546840:ℝ)),((1337957/546840:ℝ),(391061/136710:ℝ)),((391061/136710:ℝ),(3231749/1093680:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(6067/5208:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3231749/2734200:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(3231749/2734200:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1337957/1093680:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(1337957/1093680:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(706693/546840:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(706693/546840:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(391061/273420:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(391061/273420:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1008409/546840:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(1008409/546840:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(706693/364560:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(706693/364560:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3231749/1640520:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(3231749/1640520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(4343419/2187360:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(929917/416640:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(157816/68355:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(157816/68355:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1337957/546840:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(1337957/546840:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(391061/136710:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(391061/136710:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3231749/1093680:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (6067/5208:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(6067/5208:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have hr : fourTime A 1≤(44447/13888:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(44447/13888:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR] <;> linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H3,H4]

end JSP000299.S8
