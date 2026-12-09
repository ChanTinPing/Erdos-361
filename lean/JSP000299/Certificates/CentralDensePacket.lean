import JSP000299.Certificates.CentralDenseGapBounds
import JSP000299.Certificates.CentralDenseLimitClosure

namespace JSP000299.Certificates.CentralDense

/-- Isolate the four raw windows' outer span budget; actual selected
spans can only be shorter. This expression is cast to reals before
subtraction and remains continuous under moving endpoints. -/
noncomputable def fourOuterWidth (a m n cap D : ℕ) : ℝ :=
  ((fourHi m n cap D 0:ℝ)-(fourLo a n D 0:ℝ))+
  ((fourHi m n cap D 1:ℝ)-(fourLo a n D 1:ℝ))+
  ((fourHi m n cap D 2:ℝ)-(fourLo a n D 2:ℝ))+
  ((fourHi m n cap D 3:ℝ)-(fourLo a n D 3:ℝ))

/-- Only width, core counts, and anchor estimates are needed to build
the truly selected finite packet. This performs the actual extrema
choice and whole-band hole accounting; no nominal endpoint is used as
an actual selected minimum or maximum. -/
theorem finite_packet_from_real_anchors
    (S : AddSubmonoid ℕ) {a m n cap D : ℕ} {s : ℝ}
    (hs : 0<s) (hInv : (5:ℝ)/s≤1/1000)
    (haM : a≤m) (hm : m∈S) (hn : n∉S)
    (h9 : 9*m≤n+2*D) (h10 : n≤10*a+2*D) (hSmall : 2*D≤6*m)
    (hFold : ∀ j, 2≤j → ∀ z, coreStart a D j≤z → z+2*D≤j*m → z∈S)
    (hAnchorL : ∀ j : Fin 4, (j.val+1)*a∈selectedFourBands S a m n cap D j)
    (hAnchorR : ∀ j : Fin 4, j≠3 → (j.val+1)*m∈selectedFourBands S a m n cap D j)
    (hCorePos : ∀ j : Fin 4, j≠0 → coreStart a D (j.val+1)≤
      min (fourHi m n cap D j) (coreEnd m D (j.val+1)))
    (hCover : let T := selectedFourBands S a m n cap D
      JSP000299.closedPrefix S cap⊆insert 0 (T 0∪T 1∪T 2∪T 3))
    (hGap : (actualGapBound a m n cap D:ℝ)/s<92/1000)
    (hMass0 : 93/1000<((selectedFourBands S a m n cap D 0).card:ℝ)/s)
    (hMassOther : ∀ j : Fin 4, j≠0 → 149/1000<((selectedFourBands S a m n cap D j).card:ℝ)/s)
    (hD0Eq : physicalHoles (selectedFourBands S a m n cap D 0) a m=D)
    (hD0 : (D:ℝ)/s<16/1000)
    (hWidth : fourOuterWidth a m n cap D/s<1183/1000)
    (hEx : 1<((JSP000299.closedPrefix S cap).card:ℝ)/s)
    (hLeft : ((9*a:ℕ):ℝ)/s+108/1000≤(n:ℝ)/s)
    (hRight : (n:ℝ)/s+108/1000≤((6*m+min cap (coreEnd m D 4):ℕ):ℝ)/s) :
    Nonempty (DenseFinitePacket S n cap s) := by
  classical
  let T := selectedFourBands S a m n cap D
  have hExAnt (j : Fin 4) : ∃ l r : ℕ, l∈T j ∧ r∈T j ∧ l≤r ∧ T j⊆Finset.Icc l r := by
    obtain ⟨l,hl,r,hr,ho,hsub⟩ :=
      true_span_of_nonempty (T j) ⟨(j.val+1)*a,hAnchorL j⟩
    exact ⟨l,r,hl,hr,ho,hsub⟩
  choose l r hl hr hab hSpan using hExAnt
  have inNom (j : Fin 4) (z : ℕ) (hz : z∈T j) :
      fourLo a n D j≤z ∧ z≤fourHi m n cap D j :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
  have hAL (j : Fin 4) : l j≤(j.val+1)*a :=
    (Finset.mem_Icc.mp (hSpan j (hAnchorL j))).1
  have hBR (j : Fin 4) (hj : j≠3) : (j.val+1)*m≤r j :=
    (Finset.mem_Icc.mp (hSpan j (hAnchorR j hj))).2
  have hl0 : l 0=a := by
    have lo := (inNom 0 (l 0) (hl 0)).1
    have hi := hAL 0
    norm_num [fourLo] at lo hi
    omega
  have hr0 : r 0=m := by
    have hi := (inNom 0 (r 0) (hr 0)).2
    have lo := hBR 0 (by decide)
    norm_num [fourHi] at lo hi
    omega
  let H (j : Fin 4) := physicalHoles (T j) (l j) (r j)
  have H0 : H 0=physicalHoles (T 0) a m := by dsimp only [H]; rw [hl0,hr0]
  let g := actualGapBound a m n cap D
  have hg (j : Fin 4) : BackwardGap (T j) (l j) (r j) g := by
    by_cases h0 : j=0
    · subst j
      have hG := backwardGap_of_physicalHoles (T 0) (b:=r 0) (hl 0)
      exact hG.widen (by
        change H 0≤g
        rw [H0,hD0Eq]
        exact (show D≤2*D by omega).trans (le_max_left _ _))
    · exact selectedFourBands_later_gap S j h0 haM hm h9 h10 hSmall hFold
        (hAnchorL j) (hAnchorR j) (hl j) (hr j) (hSpan j) (hCorePos j h0)
  have hC (j : Fin 4) : ((H j:ℝ)+((T j).card:ℝ))≤
      (fourHi m n cap D j:ℝ)-(fourLo a n D j:ℝ)+1 := by
    have hh := physicalHoles_add_card (hSpan j)
    change H j+(T j).card=r j+1-l j at hh
    have he : H j+(T j).card+l j=r j+1 := by have ho := hab j; omega
    have hc : (H j:ℝ)+((T j).card:ℝ)+(l j:ℝ)=(r j:ℝ)+1 := by exact_mod_cast he
    have hnL : (fourLo a n D j:ℝ)≤(l j:ℝ) := by exact_mod_cast (inNom j (l j) (hl j)).1
    have hnR : (r j:ℝ)≤(fourHi m n cap D j:ℝ) := by exact_mod_cast (inNom j (r j) (hr j)).2
    linarith only [hc,hnL,hnR]
  have hCO : (JSP000299.closedPrefix S cap).card≤
      (T 0).card+(T 1).card+(T 2).card+(T 3).card+1 := by
    calc
      _ ≤ (insert 0 (T 0∪T 1∪T 2∪T 3)).card := Finset.card_le_card hCover
      _ ≤ (T 0∪T 1∪T 2∪T 3).card+1 := Finset.card_insert_le _ _
      _ ≤ (T 0).card+(T 1).card+(T 2).card+(T 3).card+1 := by
        have h1 := Finset.card_union_le (T 0) (T 1)
        have h2 := Finset.card_union_le (T 0∪T 1) (T 2)
        have h3 := Finset.card_union_le (T 0∪T 1∪T 2) (T 3)
        omega
  have hCO' : ((JSP000299.closedPrefix S cap).card:ℝ)≤
      ((T 0).card:ℝ)+((T 1).card:ℝ)+((T 2).card:ℝ)+((T 3).card:ℝ)+1 := by exact_mod_cast hCO
  have hHO : (H 0:ℝ)+(H 1:ℝ)+(H 2:ℝ)+(H 3:ℝ)+((JSP000299.closedPrefix S cap).card:ℝ)≤
      fourOuterWidth a m n cap D+5 := by
    unfold fourOuterWidth
    linarith only [hC 0,hC 1,hC 2,hC 3,hCO']
  have hHO' := div_le_div_of_nonneg_right hHO hs.le
  have hLeftForm := add_div ((H 0:ℝ)+(H 1:ℝ)+(H 2:ℝ)+(H 3:ℝ))
    ((JSP000299.closedPrefix S cap).card:ℝ) s
  have hRightForm := add_div (fourOuterWidth a m n cap D) 5 s
  rw [hLeftForm,hRightForm] at hHO'
  have hTot : ((H 0:ℝ)+(H 1:ℝ)+(H 2:ℝ)+(H 3:ℝ))/s<184/1000 := by
    linarith only [hHO',hInv,hEx,hWidth]
  have hMin1 : l 0+l 1+2*l 2≤9*a := by
    have q0 := hAL 0; have q1 := hAL 1; have q2 := hAL 2
    norm_num at q0 q1 q2
    omega
  have hMin2 : 2*l 0+2*l 1+l 2≤9*a := by
    have q0 := hAL 0; have q1 := hAL 1; have q2 := hAL 2
    norm_num at q0 q1 q2
    omega
  have hb4 : min cap (coreEnd m D 4)≤r 3 := by
    have h := selectedFourBands_true_core S h10 hFold 3 (by decide)
      (hCorePos 3 (by decide)) le_rfl
    exact (Finset.mem_Icc.mp (hSpan 3 h)).2
  have hMax : 6*m+min cap (coreEnd m D 4)≤r 0+r 1+r 2+r 3 := by
    have q0 := hBR 0 (by decide); have q1 := hBR 1 (by decide); have q2 := hBR 2 (by decide)
    norm_num at q0 q1 q2
    omega
  have LR {x y : ℕ} (h : x≤y) : (x:ℝ)/s≤(y:ℝ)/s :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hs.le
  have hInv' : (1:ℝ)/s≤1/1000 := by
    have h : (1:ℝ)/s≤(5:ℝ)/s := div_le_div_of_nonneg_right (by norm_num) hs.le
    exact h.trans hInv
  refine ⟨⟨T,l,r,g,hs,hInv',hSpan,hab,hr,?_,hg,hGap,?_,hMassOther,hCover,?_,hn,?_,?_,?_,?_,hTot⟩⟩
  · intro j z hz
    exact (Finset.mem_filter.mp hz).2
  · intro j; by_cases hj : j=0
    · simpa only [hj] using hMass0
    · have h := hMassOther j hj; linarith only [h]
  · exact (inNom 3 (r 3) (hr 3)).2
  · linarith only [LR hMin1,hLeft]
  · linarith only [LR hMin2,hLeft]
  · linarith only [LR hMax,hRight]
  · change (H 0:ℝ)/s<16/1000
    rw [H0,hD0Eq]
    exact hD0

end JSP000299.Certificates.CentralDense
