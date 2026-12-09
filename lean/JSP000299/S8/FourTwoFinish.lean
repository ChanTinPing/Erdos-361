import JSP000299.S8.FourTwoWindows

open Filter Topology
open scoped Classical
namespace JSP000299.S8
open Certificates

/-- One constant-window certificate covers the complete rank-two S8
four-layer range. Odd/even coordinates each pay exactly half the width. -/
theorem four_two_finish {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hg : q.g=2) (hk : q.k=1)
    (hA0 : 251/252≤A) (hA1 : A≤155/154)
    (hao : ∀ᶠ i in atTop,¬2∣q.a i)
    (hW : 1-9*A/10<F (capR-3*A)) (hz : ∀ t≤A,F t=0) : F capR≤1 := by
  let l := physicalCut q.r
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have hs := q.realized.scaleTop
  have hR := hs.eventually (eventually_gt_atTop (0:ℝ))
  have hlim (x : ℝ) (hx : 0≤x) : Tendsto (fun i => ((l x i:ℕ):ℝ)/q.r i) atTop (𝓝 x) :=
    tendsto_floor_mul_div q.r hs x hx
  have hle (s t : ℝ) (h : s≤t) : ∀ᶠ i in atTop,l s i≤l t i :=
    hR.mono (fun _ H => Nat.floor_mono (mul_le_mul_of_nonneg_right h H.le))
  have G0_0 : ExcludedParityWindow q.S q.r 0 (1007/1000:ℝ) (19479/10000:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 8 1
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G0_1 : ExcludedParityWindow q.S q.r 0 (19479/10000:ℝ) (199/100:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 2 4
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G0 := (G0_0.join G0_1)
  have G1_0 : ExcludedParityWindow q.S q.r 0 (127/50:ℝ) (13269/5000:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 2 3
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G1_1 : ExcludedParityWindow q.S q.r 0 (13269/5000:ℝ) (3731/1250:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 4 2
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G1_2 : ExcludedParityWindow q.S q.r 0 (3731/1250:ℝ) (39609/10000:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 6 1
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G1_3 : ExcludedParityWindow q.S q.r 0 (39609/10000:ℝ) (199/50:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 0 2 2
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G1 := (G1_0.join (G1_1.join (G1_2.join G1_3)))
  have G2_0 : ExcludedParityWindow q.S q.r 1 (127/100:ℝ) (3317/2500:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 2 6
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G2_1 : ExcludedParityWindow q.S q.r 1 (3317/2500:ℝ) (14923/10000:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 4 4
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G2_2 : ExcludedParityWindow q.S q.r 1 (14923/10000:ℝ) (4951/2500:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 6 2
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G2_3 : ExcludedParityWindow q.S q.r 1 (4951/2500:ℝ) (3693/1250:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 7 1
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G2_4 : ExcludedParityWindow q.S q.r 1 (3693/1250:ℝ) (149/50:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 4 2
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G2 := (G2_0.join (G2_1.join (G2_2.join (G2_3.join G2_4))))
  have G3_0 : ExcludedParityWindow q.S q.r 1 (381/100:ℝ) (199/50:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 2 2
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G3 := G3_0
  have G4_0 : ExcludedParityWindow q.S q.r 1 (403/100:ℝ) (2107/500:ℝ) := by
    apply fourTwo_closed_absent q hg hk hA0 hao hW 1 5 1
    · decide
    · decide
    · intro x a H1 H2; omega
    · norm_num
    · norm_num
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hc,targetR]; linarith only [hA0,hA1]
    · norm_num [hnR]
  have G4 := G4_0
  let Q0 (i : ℕ) := paritySelectedWindow (q.S i) (l (251/252:ℝ) i) (l (1007/1000:ℝ) i) 0
  have H0 := eventually_paritySelectedWindow_width q.S q.r (l (251/252:ℝ)) (l (1007/1000:ℝ)) 0
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q1 (i : ℕ) := paritySelectedWindow (q.S i) (l (199/100:ℝ) i) (l (127/50:ℝ) i) 0
  have H1 := eventually_paritySelectedWindow_width q.S q.r (l (199/100:ℝ)) (l (127/50:ℝ)) 0
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q2 (i : ℕ) := paritySelectedWindow (q.S i) (l (199/50:ℝ) i) (l capR i) 0
  have H2 := eventually_paritySelectedWindow_width q.S q.r (l (199/50:ℝ)) (l capR) 0
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q3 (i : ℕ) := paritySelectedWindow (q.S i) (l (251/252:ℝ) i) (l (127/100:ℝ) i) 1
  have H3 := eventually_paritySelectedWindow_width q.S q.r (l (251/252:ℝ)) (l (127/100:ℝ)) 1
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q4 (i : ℕ) := paritySelectedWindow (q.S i) (l (149/50:ℝ) i) (l (381/100:ℝ) i) 1
  have H4 := eventually_paritySelectedWindow_width q.S q.r (l (149/50:ℝ)) (l (381/100:ℝ)) 1
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q5 (i : ℕ) := paritySelectedWindow (q.S i) (l (199/50:ℝ) i) (l (403/100:ℝ) i) 1
  have H5 := eventually_paritySelectedWindow_width q.S q.r (l (199/50:ℝ)) (l (403/100:ℝ)) 1
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  let Q6 (i : ℕ) := paritySelectedWindow (q.S i) (l (2107/500:ℝ) i) (l capR i) 1
  have H6 := eventually_paritySelectedWindow_width q.S q.r (l (2107/500:ℝ)) (l capR) 1
    hs (hlim _ (by norm_num [hc])) (hlim _ (by norm_num [hc]))
    (hle _ _ (by norm_num [hc])) (1/1000) (by norm_num)
  have hapos : ∀ᶠ i in atTop,0<l (251/252:ℝ) i := by
    filter_upwards [(hlim (251/252:ℝ) (by norm_num)).eventually (lt_mem_nhds (by norm_num : 0<(251/252:ℝ)))] with i hi
    by_contra! H
    change 0<(l (251/252:ℝ) i:ℝ)/q.r i at hi
    rw [Nat.eq_zero_of_le_zero H] at hi
    norm_num at hi
  let P (i : ℕ) := (Finset.Icc (l (251/252:ℝ) i) (l capR i)).filter (·∈q.S i)
  have HL : Tendsto (fun i => ((P i).card:ℝ)/q.r i) atTop (𝓝 (F capR-F (251/252:ℝ))) :=
    tendsto_semigroup_closedWindow_of_prefixLimit q.realized (l (251/252:ℝ)) (l capR)
      hapos (hle _ _ (by norm_num [hc])) (hlim _ (by norm_num)) (hlim _ (by norm_num [hc]))
  rw [hz _ hA0,sub_zero] at HL
  apply le_of_tendsto_of_tendsto HL tendsto_const_nhds
  filter_upwards [G0,G1,G2,G3,G4,H0,H1,H2,H3,H4,H5,H6,hR]
    with i g0 g1 g2 g3 g4 h0 h1 h2 h3 h4 h5 h6 hi
  have HP : P i⊆Q0 i ∪ Q1 i ∪ Q2 i ∪ Q3 i ∪ Q4 i ∪ Q5 i ∪ Q6 i := by
    intro x hx
    obtain ⟨hI,hm⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    have U (p : ℕ) {u v : ℝ} (h : l u i≤x) (h' : x≤l v i) (hm' : x%2=p) :
        x∈paritySelectedWindow (q.S i) (l u i) (l v i) p :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h,h'⟩,hm,hm'⟩
    by_cases hp : x%2=0
    · by_cases H : x≤l (1007/1000:ℝ) i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (U 0 hlo H hp))))))
      · have HL1 : l (199/100:ℝ) i≤x := by
          by_contra! HC
          exact g0 x (lt_of_not_ge H).le HC.le hm hp
        by_cases H : x≤l (127/50:ℝ) i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (U 0 HL1 H hp))))))
        · have HL2 : l (199/50:ℝ) i≤x := by
            by_contra! HC
            exact g1 x (lt_of_not_ge H).le HC.le hm hp
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (U 0 HL2 hhi hp)))))
    · have hp' : x%2=1 := by omega
      by_cases H : x≤l (127/100:ℝ) i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (U 1 hlo H hp'))))
      · have HL1 : l (149/50:ℝ) i≤x := by
          by_contra! HC
          exact g2 x (lt_of_not_ge H).le HC.le hm hp'
        by_cases H : x≤l (381/100:ℝ) i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (U 1 HL1 H hp')))
        · have HL2 : l (199/50:ℝ) i≤x := by
            by_contra! HC
            exact g3 x (lt_of_not_ge H).le HC.le hm hp'
          by_cases H : x≤l (403/100:ℝ) i
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (U 1 HL2 H hp'))
          · have HL3 : l (2107/500:ℝ) i≤x := by
              by_contra! HC
              exact g4 x (lt_of_not_ge H).le HC.le hm hp'
            exact Finset.mem_union_right _ (U 1 HL3 hhi hp')
  have HH := Finset.card_le_card HP
  have C1 := Finset.card_union_le (Q0 i) (Q1 i)
  have C2 := Finset.card_union_le (Q0 i ∪ Q1 i) (Q2 i)
  have C3 := Finset.card_union_le (Q0 i ∪ Q1 i ∪ Q2 i) (Q3 i)
  have C4 := Finset.card_union_le (Q0 i ∪ Q1 i ∪ Q2 i ∪ Q3 i) (Q4 i)
  have C5 := Finset.card_union_le (Q0 i ∪ Q1 i ∪ Q2 i ∪ Q3 i ∪ Q4 i) (Q5 i)
  have C6 := Finset.card_union_le (Q0 i ∪ Q1 i ∪ Q2 i ∪ Q3 i ∪ Q4 i ∪ Q5 i) (Q6 i)
  have Hcard : (P i).card≤(Q0 i).card+(Q1 i).card+(Q2 i).card+(Q3 i).card+(Q4 i).card+(Q5 i).card+(Q6 i).card := by omega
  have HR : ((P i).card:ℝ)≤((Q0 i).card:ℝ)+((Q1 i).card:ℝ)+((Q2 i).card:ℝ)+((Q3 i).card:ℝ)+((Q4 i).card:ℝ)+((Q5 i).card:ℝ)+((Q6 i).card:ℝ) := by exact_mod_cast Hcard
  have HD := div_le_div_of_nonneg_right HR hi.le
  simp only [add_div] at HD
  change ((Q0 i).card:ℝ)/q.r i≤_ at h0
  change ((Q1 i).card:ℝ)/q.r i≤_ at h1
  change ((Q2 i).card:ℝ)/q.r i≤_ at h2
  change ((Q3 i).card:ℝ)/q.r i≤_ at h3
  change ((Q4 i).card:ℝ)/q.r i≤_ at h4
  change ((Q5 i).card:ℝ)/q.r i≤_ at h5
  change ((Q6 i).card:ℝ)/q.r i≤_ at h6
  linarith only [HD,h0,h1,h2,h3,h4,h5,h6,hc]

end JSP000299.S8
