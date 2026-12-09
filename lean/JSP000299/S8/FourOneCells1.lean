import JSP000299.S8.FourOneWindows

namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 1100000

theorem four_one_cell4 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (15881/15624:ℝ)≤A) (hb : A≤(12115/11904:ℝ)) : F capR≤1 := by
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
  have H3 : fourSlice F A 1≤(745319/2499840:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (90779/41664:ℝ) (49963/15624:ℝ) [((348679/156240:ℝ),(2003/868:ℝ)),((2003/868:ℝ),(203627/83328:ℝ)),((203627/83328:ℝ),(59411/20832:ℝ)),((59411/20832:ℝ),(492059/166656:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(348679/156240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2003/868:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(2003/868:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(203627/83328:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(203627/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(59411/20832:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(59411/20832:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(492059/166656:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (90779/41664:ℝ)≤fourTime A 2 := by
      have ht := affine_le_on_real_cell (a:=(90779/41664:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 1≤(49963/15624:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(49963/15624:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  have H4 : fourSlice F A 1+fourSlice F A 2≤(2459083/4999680:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (32251/27776:ℝ) (49963/15624:ℝ) [((32251/27776:ℝ),(492059/416640:ℝ)),((492059/416640:ℝ),(203627/166656:ℝ)),((203627/166656:ℝ),(107483/83328:ℝ)),((107483/83328:ℝ),(59411/41664:ℝ)),((59411/41664:ℝ),(152839/83328:ℝ)),((152839/83328:ℝ),(107483/55552:ℝ)),((107483/55552:ℝ),(492059/249984:ℝ)),((492059/249984:ℝ),(661669/333312:ℝ)),((348679/156240:ℝ),(2003/868:ℝ)),((2003/868:ℝ),(203627/83328:ℝ)),((203627/83328:ℝ),(59411/20832:ℝ)),((59411/20832:ℝ),(492059/166656:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(32251/27776:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(492059/416640:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(492059/416640:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(203627/166656:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(203627/166656:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(107483/83328:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(107483/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(59411/41664:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(59411/41664:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(152839/83328:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(152839/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(107483/55552:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(107483/55552:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(492059/249984:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(492059/249984:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(661669/333312:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(348679/156240:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(2003/868:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(2003/868:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(203627/83328:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(203627/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(59411/20832:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(59411/20832:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(492059/166656:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (32251/27776:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(32251/27776:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 1≤(49963/15624:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(49963/15624:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H3,H4]

theorem four_one_cell5 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (12115/11904:ℝ)≤A) (hb : A≤(127367/124992:ℝ)) : F capR≤1 := by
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
  have H3 : fourSlice F A 1≤(5279119/17498880:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (136009/62496:ℝ) (266363/83328:ℝ) [((53129/23808:ℝ),(315313/136710:ℝ)),((315313/136710:ℝ),(10677179/4374720:ℝ)),((10677179/4374720:ℝ),(3109667/1093680:ℝ)),((3109667/1093680:ℝ),(25812203/8749440:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(53129/23808:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(315313/136710:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(315313/136710:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(10677179/4374720:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(10677179/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3109667/1093680:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(3109667/1093680:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(25812203/8749440:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (136009/62496:ℝ)≤fourTime A 2 := by
      have ht := affine_le_on_real_cell (a:=(136009/62496:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-2:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 1≤(266363/83328:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(266363/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  have H4 : fourSlice F A 1+fourSlice F A 2≤(4316873/8749440:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (48217/41664:ℝ) (266363/83328:ℝ) [((48217/41664:ℝ),(25812203/21873600:ℝ)),((25812203/21873600:ℝ),(10677179/8749440:ℝ)),((10677179/8749440:ℝ),(5632171/4374720:ℝ)),((5632171/4374720:ℝ),(3109667/2187360:ℝ)),((3109667/2187360:ℝ),(7980823/4374720:ℝ)),((7980823/4374720:ℝ),(5632171/2916480:ℝ)),((5632171/2916480:ℝ),(25812203/13124160:ℝ)),((25812203/13124160:ℝ),(34727893/17498880:ℝ)),((53129/23808:ℝ),(315313/136710:ℝ)),((315313/136710:ℝ),(10677179/4374720:ℝ)),((10677179/4374720:ℝ),(3109667/1093680:ℝ)),((3109667/1093680:ℝ),(25812203/8749440:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(48217/41664:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(25812203/21873600:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(25812203/21873600:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(10677179/8749440:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(10677179/8749440:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5632171/4374720:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(5632171/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3109667/2187360:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(3109667/2187360:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(7980823/4374720:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(7980823/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(5632171/2916480:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(5632171/2916480:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(25812203/13124160:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(25812203/13124160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(34727893/17498880:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(53129/23808:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(315313/136710:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(315313/136710:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(10677179/4374720:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(10677179/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3109667/1093680:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(3109667/1093680:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(25812203/8749440:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (48217/41664:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(48217/41664:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 1≤(266363/83328:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(266363/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H3,H4]

theorem four_one_cell6 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (127367/124992:ℝ)≤A) (hb : A≤(56643/55552:ℝ)) : F capR≤1 := by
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
  have H4 : fourSlice F A 1+fourSlice F A 2≤(34539769/69995520:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (9169/7936:ℝ) (57055/17856:ℝ) [((9169/7936:ℝ),(11467447/9721600:ℝ)),((11467447/9721600:ℝ),(4742471/3888640:ℝ)),((4742471/3888640:ℝ),(7502437/5832960:ℝ)),((7502437/5832960:ℝ),(1379983/972160:ℝ)),((1379983/972160:ℝ),(3537427/1944320:ℝ)),((3537427/1944320:ℝ),(7502437/3888640:ℝ)),((7502437/3888640:ℝ),(11467447/5832960:ℝ)),((11467447/5832960:ℝ),(15432457/7777280:ℝ)),((2789113/1249920:ℝ),(420311/182280:ℝ)),((420311/182280:ℝ),(4742471/1944320:ℝ)),((4742471/1944320:ℝ),(1379983/486080:ℝ)),((1379983/486080:ℝ),(11467447/3888640:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(9169/7936:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11467447/9721600:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(11467447/9721600:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(4742471/3888640:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(4742471/3888640:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(7502437/5832960:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(7502437/5832960:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1379983/972160:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(1379983/972160:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(3537427/1944320:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(3537427/1944320:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(7502437/3888640:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(7502437/3888640:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11467447/5832960:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(11467447/5832960:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(15432457/7777280:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 3 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(7/3:ℝ)) (b:=(-1/10:ℝ)) (u:=(2789113/1249920:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(420311/182280:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-32/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/2:ℝ)) (b:=(-1/4:ℝ)) (u:=(420311/182280:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(4742471/1944320:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-83/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-7/10:ℝ)) (u:=(4742471/1944320:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(1379983/486080:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-236/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3:ℝ)) (b:=(-1/5:ℝ)) (u:=(1379983/486080:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11467447/3888640:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-131/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (9169/7936:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(9169/7936:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 1≤(57055/17856:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-1:ℝ)) (u:=(57055/17856:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H4]

theorem four_one_cell7 {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) (ha : (56643/55552:ℝ)≤A) (hb : A≤(255053/249984:ℝ)) : F capR≤1 := by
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
  have H4 : fourSlice F A 2≤(6684053/34997760:ℝ) := by
    have HS := profile_mass_after_constant_windows F hu (96115/83328:ℝ) (60413/27776:ℝ) [((96115/83328:ℝ),(51582617/43747200:ℝ)),((51582617/43747200:ℝ),(21327881/17498880:ℝ)),((21327881/17498880:ℝ),(11242969/8749440:ℝ)),((11242969/8749440:ℝ),(6200513/4374720:ℝ)),((6200513/4374720:ℝ),(15875197/8749440:ℝ)),((15875197/8749440:ℝ),(11242969/5832960:ℝ)),((11242969/5832960:ℝ),(51582617/26248320:ℝ)),((51582617/26248320:ℝ),(69436327/34997760:ℝ))]
      (by norm_num [WindowGaps]) (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 5
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(6/5:ℝ)) (b:=(-2/25:ℝ)) (u:=(96115/83328:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(51582617/43747200:ℝ)) (b:=(0:ℝ)) (u:=(68/35:ℝ)) (v:=(-131/175:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 5 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(5/4:ℝ)) (b:=(-1/8:ℝ)) (u:=(51582617/43747200:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(21327881/17498880:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-83/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(4/3:ℝ)) (b:=(-1/5:ℝ)) (u:=(21327881/17498880:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11242969/8749440:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-67/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 7 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(3/2:ℝ)) (b:=(-7/20:ℝ)) (u:=(11242969/8749440:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(6200513/4374720:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-118/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 8 1
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-4/5:ℝ)) (u:=(6200513/4374720:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(15875197/8749440:ℝ)) (b:=(0:ℝ)) (u:=(68/7:ℝ)) (v:=(-271/35:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 6 2
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-3/10:ℝ)) (u:=(15875197/8749440:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(11242969/5832960:ℝ)) (b:=(0:ℝ)) (u:=(34/7:ℝ)) (v:=(-201/70:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 4 3
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-2/15:ℝ)) (u:=(11242969/5832960:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(51582617/26248320:ℝ)) (b:=(0:ℝ)) (u:=(68/21:ℝ)) (v:=(-131/105:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
        · apply fourOne_closed_absent q hG hK hA0 hA1 hW hOffset 2 4
          · decide
          · decide
          · norm_num
          · norm_num
          · have hx := affine_le_on_real_cell (a:=(2:ℝ)) (b:=(-1/20:ℝ)) (u:=(51582617/26248320:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx]
          · have hx := affine_le_on_real_cell (a:=(69436327/34997760:ℝ)) (b:=(0:ℝ)) (u:=(17/7:ℝ)) (v:=(-61/140:ℝ)) ha hb (by norm_num) (by norm_num)
            norm_num; linarith only [hx])
    have hl : (96115/83328:ℝ)≤fourTime A 3 := by
      have ht := affine_le_on_real_cell (a:=(96115/83328:ℝ)) (b:=(0:ℝ)) (u:=(59/14:ℝ)) (v:=(-3:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have hr : fourTime A 2≤(60413/27776:ℝ) := by
      have ht := affine_le_on_real_cell (a:=(59/14:ℝ)) (b:=(-2:ℝ)) (u:=(60413/27776:ℝ)) (v:=(0:ℝ)) ha hb (by norm_num) (by norm_num)
      norm_num [fourTime,capR]; linarith only [ht]
    have HM := hm hl
    have HN := hm hr
    norm_num at HS
    unfold fourSlice
    linarith only [HS,HM,HN]
  linarith only [ha,hb,hX,H0,H1,H2,H4]

end JSP000299.S8
