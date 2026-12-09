import JSP000299.Certificates.CentralDenseTrueGaps

namespace JSP000299.Certificates.CentralDense

/-- A real low-side core is selected throughout its intersection with
the cap window; the lower reflected boundary cannot cut it away. -/
theorem selectedFourBands_true_core
    (S : AddSubmonoid ℕ) {a m n cap D : ℕ}
    (h10 : n≤10*a+2*D)
    (hFold : ∀ j, 2≤j → ∀ z, coreStart a D j≤z → z+2*D≤j*m → z∈S)
    (i : Fin 4) (hi : i≠0) {z : ℕ}
    (hL : coreStart a D (i.val+1)≤z)
    (hR : z≤min (fourHi m n cap D i) (coreEnd m D (i.val+1))) :
    z∈selectedFourBands S a m n cap D i := by
  classical
  have hj : 2 ≤ i.val+1 := by
    have hh : 0 < i.val := Nat.pos_of_ne_zero (fun he => hi (Fin.ext he))
    omega
  have hRR : z+2*D≤(i.val+1)*m := by
    have h := hR.trans (min_le_right _ _)
    dsimp only [coreEnd] at h
    have h' : 2*D≤z := by dsimp only [coreStart] at hL; omega
    omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_,hR.trans (min_le_left _ _)⟩,hFold (i.val+1) hj z hL hRR⟩
  fin_cases i
  · exact (hi rfl).elim
  · change n-(8*a+2*D)≤z
    change 2*a+2*D≤z at hL
    omega
  · change n-(7*a+2*D)≤z
    change 3*a+2*D≤z at hL
    omega
  · change n-(6*a+2*D)≤z
    change 4*a+2*D≤z at hL
    omega

theorem selectedFourBands_core_count
    (S : AddSubmonoid ℕ) {a m n cap D : ℕ}
    (h10 : n≤10*a+2*D)
    (hFold : ∀ j, 2≤j → ∀ z, coreStart a D j≤z → z+2*D≤j*m → z∈S)
    (i : Fin 4) (hi : i≠0) :
    (min (fourHi m n cap D i) (coreEnd m D (i.val+1))+1)-coreStart a D (i.val+1)≤
      (selectedFourBands S a m n cap D i).card := by
  have hSub : Finset.Icc (coreStart a D (i.val+1))
      (min (fourHi m n cap D i) (coreEnd m D (i.val+1)))⊆
      selectedFourBands S a m n cap D i := by
    intro z hz
    obtain ⟨hL,hR⟩ := Finset.mem_Icc.mp hz
    exact selectedFourBands_true_core S h10 hFold i hi hL hR
  have h := Finset.card_le_card hSub
  norm_num only [Nat.card_Icc] at h
  exact h

/-- The true first-band window and the early semigroup window coincide
exactly at the actual maximum, even if the normalized maximum falls at
an endpoint. -/
theorem selectedFourBands_first_eq_early
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {a m n : ℕ→ℕ}
    (i cap D : ℕ) (hmE : m i≤centralEarlyCap scale a i)
    (hMax : ∀ z∈S i, z≤centralEarlyCap scale a i → z≤m i) :
    selectedFourBands (S i) (a i) (m i) (n i) cap D 0 = centralEarlyWindow S scale a i := by
  classical
  ext z
  change (z∈(Finset.Icc (a i) (m i)).filter (·∈S i)) ↔
    z∈(Finset.Icc (a i) (centralEarlyCap scale a i)).filter (·∈S i)
  simp only [Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1,h2⟩,hS⟩ => ⟨⟨h1,h2.trans hmE⟩,hS⟩,
    fun ⟨⟨h1,h2⟩,hS⟩ => ⟨⟨h1,hMax z hS h2⟩,hS⟩⟩

end JSP000299.Certificates.CentralDense
