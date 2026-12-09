import JSP000299.Certificates.CentralDenseMembership

namespace JSP000299.Certificates.CentralDense

def actualGapBound (a m n cap D : ℕ) : ℕ :=
  max (2*D) (max (10*a+2*D-n) (max (n+2*D-9*m) (cap-4*m)))

/-- A contiguous core with a genuine left anchor suffices for small gaps.
If the cap cuts the right anchor away, the last point of the truncated
core plays its role. -/
theorem backwardGap_of_capped_core
    (T : Finset ℕ) {a b p q cap e g : ℕ}
    (ha : a∈T) (hp : p∈T) (hSpan : T⊆Finset.Icc a b) (hB : b≤cap)
    (hR : q≤cap → q∈T) (hPgap : p≤a+g) (hQgap : cap≤q+g) (he : e≤g)
    (hpos : p+e≤min cap (q-e))
    (hCore : ∀ z, p+e≤z → z≤min cap (q-e) → z∈T) :
    BackwardGap T a b g := by
  have hpa := (Finset.mem_Icc.mp (hSpan hp)).1
  let r := min cap (q-e)
  have hr : r∈T := hCore r hpos le_rfl
  have hb₀ := (Finset.mem_Icc.mp (hSpan hr)).2
  by_cases hqc : q≤cap
  · have heq : r=q-e := min_eq_right (Nat.sub_le _ _ |>.trans hqc)
    have hqr := (Finset.mem_Icc.mp (hSpan (hR hqc))).2
    exact backwardGap_of_true_core T ha hp (hR hqc)
      ⟨hpa,by omega,hpos,by omega,hqr⟩ hCore
      ⟨hPgap,by omega,by omega,hB.trans hQgap⟩
  · have hGap : b≤r+g := by
      rcases le_total cap (q-e) with h|h
      · have eq : r=cap := min_eq_left h
        omega
      · have eq : r=q-e := min_eq_right h
        omega
    exact backwardGap_of_true_core T ha hp hr
      ⟨hpa,by omega,hpos,le_rfl,hb₀⟩ hCore
      ⟨hPgap,by omega,by omega,hGap⟩

/-- Every actual later band has a uniformly bounded backward gap from
the specific Lev core and reflection windows. There is no appeal to a
model in which the band's nominal endpoints themselves must be selected. -/
theorem selectedFourBands_later_gap
    (S : AddSubmonoid ℕ) {a m n cap D lo hi : ℕ} (i : Fin 4) (hi0 : i≠0)
    (haM : a≤m) (hm : m∈S)
    (h9 : 9*m≤n+2*D) (h10 : n≤10*a+2*D) (hSmall : 2*D≤6*m)
    (hFold : ∀ j, 2≤j → ∀ z, coreStart a D j≤z → z+2*D≤j*m → z∈S)
    (hEarly : (i.val+1)*a∈selectedFourBands S a m n cap D i)
    (hLate : i≠3 → (i.val+1)*m∈selectedFourBands S a m n cap D i)
    (hlo : lo∈selectedFourBands S a m n cap D i) (hhi : hi∈selectedFourBands S a m n cap D i)
    (hSpan : selectedFourBands S a m n cap D i⊆Finset.Icc lo hi)
    (hpos : coreStart a D (i.val+1)≤min (fourHi m n cap D i) (coreEnd m D (i.val+1))) :
    BackwardGap (selectedFourBands S a m n cap D i) lo hi (actualGapBound a m n cap D) := by
  classical
  let g := actualGapBound a m n cap D
  let B := fourHi m n cap D i
  have h₂ : 2*D≤g := le_max_left _ _
  have hL : 10*a+2*D-n≤g := (le_max_left _ _).trans (le_max_right _ _)
  have hR : n+2*D-9*m≤g := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCap : cap-4*m≤g := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ho := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1).1
  have hB : hi≤B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hhi).1).2
  have hPgap : (i.val+1)*a≤lo+g := by
    fin_cases i
    · exact (hi0 rfl).elim
    · change 2*a≤lo+g
      change n-(8*a+2*D)≤lo at ho
      omega
    · change 3*a≤lo+g
      change n-(7*a+2*D)≤lo at ho
      omega
    · change 4*a≤lo+g
      change n-(6*a+2*D)≤lo at ho
      omega
  have hQgap : B≤(i.val+1)*m+g := by
    fin_cases i
    · exact (hi0 rfl).elim
    · change n-(7*m-2*D)≤2*m+g
      omega
    · change n-(6*m-2*D)≤3*m+g
      omega
    · change cap≤4*m+g
      omega
  have hCore : ∀ z, (i.val+1)*a+2*D≤z → z≤min B ((i.val+1)*m-2*D) →
      z∈selectedFourBands S a m n cap D i :=
    fun _ hzL hzR => selectedFourBands_true_core S h10 hFold i hi0 hzL hzR
  have hQR : (i.val+1)*m≤B → (i.val+1)*m∈selectedFourBands S a m n cap D i := by
    intro hmb
    by_cases h3 : i=3
    · subst i
      have hmem : 4*m∈S := by simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hm 4
      have hLo : mirrorEnd n a D 6≤4*m := by dsimp only [mirrorEnd,coreStart]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLo,hmb⟩,hmem⟩
    · exact hLate h3
  exact backwardGap_of_capped_core (selectedFourBands S a m n cap D i)
    hlo hEarly hSpan hB hQR hPgap hQgap h₂ hpos hCore

end JSP000299.Certificates.CentralDense
