import JSP000299.Certificates.CentralDenseCores
import JSP000299.Certificates.CentralRankOne

namespace JSP000299.Certificates.CentralDense
open scoped Classical

def coreStart (a D j : ℕ) : ℕ := j*a+2*D
def coreEnd (m D j : ℕ) : ℕ := j*m-2*D
def mirrorStart (n m D j : ℕ) : ℕ := n-coreEnd m D j
def mirrorEnd (n a D j : ℕ) : ℕ := n-coreStart a D j

def fourLo (a n D : ℕ) : Fin 4→ℕ :=
  ![a,mirrorEnd n a D 8,mirrorEnd n a D 7,mirrorEnd n a D 6]

def fourHi (m n cap D : ℕ) : Fin 4→ℕ :=
  ![m,mirrorStart n m D 7,mirrorStart n m D 6,cap]

noncomputable def selectedFourBands (S : AddSubmonoid ℕ) (a m n cap D : ℕ) :
    Fin 4→Finset ℕ :=
  fun i => (Finset.Icc (fourLo a n D i) (fourHi m n cap D i)).filter (·∈S)

/-- Exact coverage by four true integer slices. This uses the actual
6th, 7th and 8th cores: none of the apparent missing mass is introduced
as a real-prefix axiom, and there is no rounding error in the cover. -/
theorem selectedFourBands_cover
    (S : AddSubmonoid ℕ) (a m n cap E D : ℕ)
    (hn : n∉S) (hMin : ∀ x∈S, 0<x → a≤x) (hMax : ∀ x∈S, x≤E → x≤m)
    (hE : mirrorStart n m D 8≤E)
    (hEnd : ∀ j, 6≤j → j≤8 → coreEnd m D j≤n)
    (hOrd : ∀ j, 6≤j → j≤8 → coreStart a D j≤coreEnd m D j)
    (hCore : ∀ j, 6≤j → j≤8 → ∀ z, coreStart a D j≤z → z≤coreEnd m D j → z∈S) :
    let T := selectedFourBands S a m n cap D
    JSP000299.closedPrefix S cap⊆insert 0 (T 0∪T 1∪T 2∪T 3) := by
  classical
  let T := selectedFourBands S a m n cap D
  have hgap (j : ℕ) (hL : 6≤j) (hH : j≤8) :
      ∀ z, mirrorStart n m D j≤z → z≤mirrorEnd n a D j → z∉S :=
    fun _ hzL hzR => reflected_core_forbids S hn (hEnd j hL hH) (hOrd j hL hH)
      (hCore j hL hH) hzL hzR
  change JSP000299.closedPrefix S cap⊆insert 0 (T 0∪T 1∪T 2∪T 3)
  intro z hz
  have hz' : z≤cap ∧ z∈S := by
    simpa only [JSP000299.closedPrefix,Finset.mem_filter,Finset.mem_Icc,Nat.zero_le,true_and] using hz
  by_cases hzero : z=0
  · subst z
    exact Finset.mem_insert_self _ _
  have hzA := hMin z hz'.2 (Nat.pos_of_ne_zero hzero)
  have hfull := four_band_membership S hz'.2 hzA hz'.1 hMax hE
    (hgap 8 (by decide) (by decide)) (hgap 7 (by decide) (by decide))
    (hgap 6 (by decide) (by decide))
  have hOne : ∃ i : Fin 4, z∈T i := by
    rcases hfull with h|h|h|h
    · exact ⟨0,Finset.mem_filter.mpr ⟨h,hz'.2⟩⟩
    · exact ⟨1,Finset.mem_filter.mpr ⟨h,hz'.2⟩⟩
    · exact ⟨2,Finset.mem_filter.mpr ⟨h,hz'.2⟩⟩
    · exact ⟨3,Finset.mem_filter.mpr ⟨h,hz'.2⟩⟩
  obtain ⟨j,hj⟩ := hOne
  apply Finset.mem_insert_of_mem
  fin_cases j <;>
    simp only [Finset.mem_union] <;> tauto

/-- The two directed folds at their integer endpoints force both
true (j a)/(j m) anchors for bands 1–3 and the left anchor in
the truncated fourth band. -/
theorem selectedFourBands_anchors
    (S : AddSubmonoid ℕ) {a m n cap D : ℕ}
    (ha : a∈S) (hm : m∈S) (ham : a≤m)
    (h9 : 9*m≤n+2*D) (h10 : n≤10*a+2*D) (h4 : 4*a≤cap)
    (hHoleSmall : 2*D≤6*m) :
    let T := selectedFourBands S a m n cap D
    (∀ i : Fin 4, (i.val+1)*a∈T i) ∧
      ∀ i : Fin 4, i≠3 → (i.val+1)*m∈T i := by
  classical
  let T := selectedFourBands S a m n cap D
  have hLeft (j : ℕ) : j*a∈S := by simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem ha j
  have hRight (j : ℕ) : j*m∈S := by simpa only [Nat.nsmul_eq_mul] using S.nsmul_mem hm j
  constructor
  · intro i
    have hh := hLeft (i.val+1)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hh⟩
    all_goals fin_cases i <;>
      norm_num [fourLo,fourHi,mirrorStart,mirrorEnd,coreStart,coreEnd] <;> omega
  · intro i hi
    have hh := hRight (i.val+1)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hh⟩
    all_goals
      fin_cases i <;> first
      | exact (hi rfl).elim
      | norm_num [fourLo,fourHi,mirrorStart,mirrorEnd,coreStart,coreEnd] <;> omega


/-- The direction of the two rank-one folds is an exact finite
statement once the opposite endpoints straddle the target. -/
theorem oriented_nine_ten_from_cores
    (S : AddSubmonoid ℕ) {a m n D : ℕ}
    (hn : n∉S)
    (h9 : ∀ z, 9*a+2*D≤z → z+2*D≤9*m → z∈S)
    (h10 : ∀ z, 10*a+2*D≤z → z+2*D≤10*m → z∈S)
    (hL : 9*a+2*D≤n) (hR : n+2*D≤10*m) :
    9*m<n+2*D ∧ n<10*a+2*D := by
  constructor
  · by_contra! h
    exact hn (h9 n hL h)
  · by_contra! h
    exact hn (h10 n h hR)

end JSP000299.Certificates.CentralDense
