import JSP000299.Certificates.CentralDenseDispatcher

open scoped BigOperators

namespace JSP000299.Certificates.CentralDense

def slotsOne : Fin 4→Fin 4 := ![0,1,2,2]
def slotsTwo : Fin 5→Fin 4 := ![0,0,1,1,2]

@[simp] theorem slotsOne_sum (x : Fin 4→ℕ) :
    (∑ i, x (slotsOne i))=x 0+x 1+2*x 2 := by
  norm_num [slotsOne,Fin.sum_univ_succ] <;> omega

@[simp] theorem slotsTwo_sum (x : Fin 4→ℕ) :
    (∑ i, x (slotsTwo i))=2*x 0+2*x 1+x 2 := by
  norm_num [slotsTwo,Fin.sum_univ_succ] <;> omega

theorem allFour_sum (x : Fin 4→ℕ) : (∑ i, x i)=x 0+x 1+x 2+x 3 := by
  have h3 : Fin.succ (2:Fin 3)=(3:Fin 4) := by decide
  norm_num [Fin.sum_univ_succ,h3] <;> omega

/-- Closing the dense branch only needs true band membership, rounded
asymptotic mass and gap margins, and the three approximate endpoint
orientations. All mixed integer sumsets and choices of two cheap slots
are generated internally. -/
theorem finite_dense_bound_from_true_statistics
    (S : AddSubmonoid ℕ) (T : Fin 4→Finset ℕ) (a b : Fin 4→ℕ)
    (n C g : ℕ) {s : ℝ} (hs : 0<s) (hInv : 1/s≤1/1000)
    (hB : ∀ j, T j⊆Finset.Icc (a j) (b j))
    (hab : ∀ j, a j≤b j) (hb : ∀ j, b j∈T j) (hT : ∀ j z, z∈T j → z∈S)
    (hg : ∀ j, BackwardGap (T j) (a j) (b j) g) (hgn : (g:ℝ)/s<92/1000)
    (hmass : ∀ j, 93/1000<((T j).card:ℝ)/s)
    (hmassOther : ∀ j, j≠0 → 149/1000<((T j).card:ℝ)/s)
    (hCover : JSP000299.closedPrefix S C ⊆ insert 0 (T 0∪T 1∪T 2∪T 3))
    (hbC : b 3≤C) (hn : n∉S)
    (hOL1 : ((a 0+a 1+2*a 2:ℕ):ℝ)/s+108/1000≤(n:ℝ)/s)
    (hOL2 : ((2*a 0+2*a 1+a 2:ℕ):ℝ)/s+108/1000≤(n:ℝ)/s)
    (hOR3 : (n:ℝ)/s+108/1000≤((b 0+b 1+b 2+b 3:ℕ):ℝ)/s)
    (h₀ : (physicalHoles (T 0) (a 0) (b 0):ℝ)/s<16/1000)
    (hTot : let D (j : Fin 4) := physicalHoles (T j) (a j) (b j)
      ((D 0:ℝ)+(D 1:ℝ)+(D 2:ℝ)+(D 3:ℝ))/s<184/1000) :
    ((JSP000299.closedPrefix S C).card:ℝ)≤(C:ℝ)-(n:ℝ)/3+5 := by
  let D (j : Fin 4) := physicalHoles (T j) (a j) (b j)
  have hD0 : (D 0:ℝ)/s<92/1000 := by linarith only [h₀]
  have hD12 : (D 1:ℝ)/s<92/1000 ∨ (D 2:ℝ)/s<92/1000 := by
    by_contra! h
    have h0 : 0≤(D 0:ℝ)/s := div_nonneg (Nat.cast_nonneg _) hs.le
    have h3 : 0≤(D 3:ℝ)/s := div_nonneg (Nat.cast_nonneg _) hs.le
    change ((D 0:ℝ)+(D 1:ℝ)+(D 2:ℝ)+(D 3:ℝ))/s<184/1000 at hTot
    simp only [add_div] at hTot
    linarith only [h,h0,h3,hTot]
  have hCheap1 : ∃ u v, u≠v ∧ (D (slotsOne u):ℝ)/s<92/1000 ∧
      (D (slotsOne v):ℝ)/s<92/1000 := by
    rcases hD12 with h|h
    · exact ⟨0,1,by decide,hD0,h⟩
    · exact ⟨0,2,by decide,hD0,h⟩
  have hCheap2 : ∃ u v, u≠v ∧ (D (slotsTwo u):ℝ)/s<92/1000 ∧
      (D (slotsTwo v):ℝ)/s<92/1000 := ⟨0,1,by decide,hD0,hD0⟩
  have hCheap3 : ∃ u v : Fin 4, u≠v ∧ (D u:ℝ)/s<92/1000 ∧
      (D v:ℝ)/s<92/1000 := by
    rcases hD12 with h|h
    · exact ⟨0,1,by decide,hD0,h⟩
    · exact ⟨0,2,by decide,hD0,h⟩
  obtain ⟨p₁,hp₁,hHalf₁,hCore₁⟩ := mixed_witness_from_band_statistics
    (by decide : 4≤4) S T a b slotsOne hs hInv hab hT hB hb hg hgn hmass hmassOther h₀
    ⟨0,rfl⟩ hCheap1
  obtain ⟨p₂,hp₂,hHalf₂,hCore₂⟩ := mixed_witness_from_band_statistics
    (by decide : 4≤5) S T a b slotsTwo hs hInv hab hT hB hb hg hgn hmass hmassOther h₀
    ⟨0,rfl⟩ hCheap2
  obtain ⟨p₃,hp₃,hHalf₃,hCore₃⟩ := mixed_witness_from_band_statistics
    (by decide : 4≤4) S T a b (fun i => i) hs hInv hab hT hB hb hg hgn hmass hmassOther h₀
    ⟨0,rfl⟩ hCheap3
  change 2*p₁≤∑ i,D (slotsOne i) at hHalf₁
  change 2*p₂≤∑ i,D (slotsTwo i) at hHalf₂
  change 2*p₃≤∑ i,D i at hHalf₃
  rw [slotsOne_sum D] at hHalf₁
  rw [slotsTwo_sum D] at hHalf₂
  rw [allFour_sum D] at hHalf₃
  rw [slotsOne_sum a,slotsOne_sum b] at hCore₁
  rw [slotsTwo_sum a,slotsTwo_sum b] at hCore₂
  rw [allFour_sum a,allFour_sum b] at hCore₃
  have hLeft1 : a 0+a 1+2*a 2+p₁≤n := by
    have hh : (((a 0+a 1+2*a 2+p₁:ℕ):ℝ)/s)≤(n:ℝ)/s := by
      rw [Nat.cast_add,add_div]
      linarith only [hOL1,hp₁]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 hh
  have hLeft2 : 2*a 0+2*a 1+a 2+p₂≤n := by
    have hh : (((2*a 0+2*a 1+a 2+p₂:ℕ):ℝ)/s)≤(n:ℝ)/s := by
      rw [Nat.cast_add,add_div]
      linarith only [hOL2,hp₂]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 hh
  have hRight3 : n+p₃≤b 0+b 1+b 2+b 3 := by
    have hh : (((n+p₃:ℕ):ℝ)/s)≤(((b 0+b 1+b 2+b 3:ℕ):ℝ)/s) := by
      rw [Nat.cast_add,add_div]
      linarith only [hOR3,hp₃]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 hh
  exact finite_four_band_bound_of_mixed_cores S T a b n C p₁ p₂ p₃
    hB hab hn hbC hCover hCore₁ hCore₂ hCore₃ hLeft1 hLeft2 hRight3 hHalf₁ hHalf₂ hHalf₃

end JSP000299.Certificates.CentralDense
