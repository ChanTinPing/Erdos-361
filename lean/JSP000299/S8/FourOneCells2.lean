import JSP000299.S8.FourOneWindows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem four_one_cell8 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (255053/249984:ℝ)≤A) (hb : A≤(21281/20832:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(2,0),(1,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_row F A hT hA0 hz [(1,0),(2,1)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H1
  have H2 := four_slice_three_endpoint q hz hA0 hA2
  have H4 : fourSlice F A 2≤(1664713/8749440:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (7983/6944:ℝ) (271699/124992:ℝ) [((7983/6944:ℝ),(52499/45570:ℝ)),((52499/45570:ℝ),(4295069/3645600:ℝ)),((4295069/3645600:ℝ),(1775117/1458240:ℝ)),((1775117/1458240:ℝ),(311711/243040:ℝ)),((311711/243040:ℝ),(515141/364560:ℝ)),((515141/364560:ℝ),(1315729/729120:ℝ)),((1315729/729120:ℝ),(935133/486080:ℝ)),((935133/486080:ℝ),(4295069/2187360:ℝ)),((4295069/2187360:ℝ),(5784739/2916480:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/6:ℝ)) (b:=(-1/20:ℝ)) (u:=(7983/6944:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(52499/45570:ℝ)) (b:=(0:ℝ)) (u:=(34/21:ℝ)) (v:=(-16/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(52499/45570:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(4295069/3645600:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(4295069/3645600:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1775117/1458240:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(1775117/1458240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(311711/243040:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(311711/243040:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(515141/364560:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(515141/364560:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1315729/729120:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(1315729/729120:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(935133/486080:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(935133/486080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(4295069/2187360:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(4295069/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5784739/2916480:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (7983/6944:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(7983/6944:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 2≤(271699/124992:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-2:ℝ)) (u:=(271699/124992:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H4]

theorem four_one_cell9 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (21281/20832:ℝ)≤A) (hb : A≤(4583/4464:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(2,0),(1,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_row F A hT hA0 hz [(1,0),(2,1)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H1
  have H2 := four_slice_three_endpoint q hz hA0 hA2
  have H4 : fourSlice F A 2≤(118703/624960:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (11815/10416:ℝ) (22615/10416:ℝ) [((11815/10416:ℝ),(11227/9765:ℝ)),((11227/9765:ℝ),(917387/781200:ℝ)),((917387/781200:ℝ),(378491/312480:ℝ)),((378491/312480:ℝ),(198859/156240:ℝ)),((198859/156240:ℝ),(109043/78120:ℝ)),((109043/78120:ℝ),(275767/156240:ℝ)),((275767/156240:ℝ),(198859/104160:ℝ)),((198859/104160:ℝ),(917387/468720:ℝ)),((917387/468720:ℝ),(1238197/624960:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/6:ℝ)) (b:=(-1/20:ℝ)) (u:=(11815/10416:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11227/9765:ℝ)) (b:=(0:ℝ)) (u:=(34/21:ℝ)) (v:=(-16/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(11227/9765:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(917387/781200:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(917387/781200:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(378491/312480:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(378491/312480:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(198859/156240:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(198859/156240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(109043/78120:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(109043/78120:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(275767/156240:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(275767/156240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(198859/104160:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(198859/104160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(917387/468720:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(917387/468720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1238197/624960:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (11815/10416:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(11815/10416:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 2≤(22615/10416:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-2:ℝ)) (u:=(22615/10416:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H4]

theorem four_one_cell10 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (4583/4464:ℝ)≤A) (hb : A≤(64481/62496:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(2,0),(1,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_row F A hT hA0 hz [(1,0),(2,1)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H1
  have H2 := four_slice_three_endpoint q hz hA0 hA2
  have H4 : fourSlice F A 2≤(1591981/8749440:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (23311/20832:ℝ) (33763/15624:ℝ) [((23311/20832:ℝ),(17315299/15311520:ℝ)),((17315299/15311520:ℝ),(156859/136710:ℝ)),((156859/136710:ℝ),(12801629/10936800:ℝ)),((12801629/10936800:ℝ),(5272397/4374720:ℝ)),((5272397/4374720:ℝ),(2762653/2187360:ℝ)),((2762653/2187360:ℝ),(1507781/1093680:ℝ)),((1507781/1093680:ℝ),(3774289/2187360:ℝ)),((3774289/2187360:ℝ),(2762653/1458240:ℝ)),((2762653/1458240:ℝ),(12801629/6562080:ℝ)),((12801629/6562080:ℝ),(17315299/8749440:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 7
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(8/7:ℝ)) (b:=(-1/35:ℝ)) (u:=(23311/20832:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(17315299/15311520:ℝ)) (b:=(0:ℝ)) (u:=(68/49:ℝ)) (v:=(-61/245:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/6:ℝ)) (b:=(-1/20:ℝ)) (u:=(17315299/15311520:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(156859/136710:ℝ)) (b:=(0:ℝ)) (u:=(34/21:ℝ)) (v:=(-16/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(156859/136710:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(12801629/10936800:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(12801629/10936800:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5272397/4374720:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(5272397/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2762653/2187360:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(2762653/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1507781/1093680:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(1507781/1093680:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3774289/2187360:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(3774289/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2762653/1458240:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(2762653/1458240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(12801629/6562080:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(12801629/6562080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(17315299/8749440:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (23311/20832:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(23311/20832:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 2≤(33763/15624:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-2:ℝ)) (u:=(33763/15624:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H4]

theorem four_one_cell11 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (64481/62496:ℝ)≤A) (hb : A≤(225/217:ℝ)) : F capR≤1 := by
  have hA2 : A≤59/56 := by linarith only [hA1]
  have hX := four_slice_sum F A hz
  have hm := (realized_standard_prefix_bounds q.realized).1
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H0 := four_slice_row F A hT hA0 hz [(2,0),(1,2)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H0
  have H1 := four_slice_row F A hT hA0 hz [(1,0),(2,1)]
    (by simp <;> decide)
    (by simp [capR]; repeat' constructor <;> linarith only [hA0,hA1,hb])
    (by norm_num [capR,targetR]; linarith only [ha])
  norm_num at H1
  have H2 := four_slice_one_span q hA2
  norm_num [capR] at H2
  have H3 := four_slice_three_endpoint q hz hA0 hA2
  have H4 : fourSlice F A 2+fourSlice F A 3≤(2270609/8749440:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (64481/62496:ℝ) (9601/4464:ℝ) [((2435359/2187360:ℝ),(12011/10633:ℝ)),((12011/10633:ℝ),(5218/4557:ℝ)),((5218/4557:ℝ),(8861/7595:ℝ)),((8861/7595:ℝ),(3643/3038:ℝ)),((3643/3038:ℝ),(5711/4557:ℝ)),((5711/4557:ℝ),(2068/1519:ℝ)),((2068/1519:ℝ),(2561/1519:ℝ)),((2561/1519:ℝ),(2609/1519:ℝ)),((2609/1519:ℝ),(5711/3038:ℝ)),((5711/3038:ℝ),(8861/4557:ℝ)),((2435359/1249920:ℝ),(12011/6076:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 7
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(8/7:ℝ)) (b:=(-1/35:ℝ)) (u:=(2435359/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(12011/10633:ℝ)) (b:=(0:ℝ)) (u:=(68/49:ℝ)) (v:=(-61/245:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 6
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/6:ℝ)) (b:=(-1/20:ℝ)) (u:=(12011/10633:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5218/4557:ℝ)) (b:=(0:ℝ)) (u:=(34/21:ℝ)) (v:=(-16/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(5218/4557:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(8861/7595:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(8861/7595:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3643/3038:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(3643/3038:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5711/4557:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(5711/4557:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2068/1519:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(2068/1519:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2561/1519:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/4:ℝ)) (b:=(-3/40:ℝ)) (u:=(2561/1519:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2609/1519:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-24/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(2609/1519:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5711/3038:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(5711/3038:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(8861/4557:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(2435359/1249920:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(12011/6076:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (64481/62496:ℝ)≤fourTime A 4 := by
      have ht := affine_le_on_real_cell (a:=(64481/62496:ℝ)) (b:=(0:ℝ)) (u:=(0:ℝ)) (v:=(1:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 2≤(9601/4464:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-2:ℝ)) (u:=(9601/4464:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H3,H4]

end JSP000299.S8
