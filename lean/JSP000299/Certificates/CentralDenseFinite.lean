import JSP000299.Certificates.CentralDenseSlots
import JSP000299.Certificates.CentralDenseBudget

namespace JSP000299.Certificates.CentralDense

/-- Exact finite output of the three oriented mixed integer cores.
The four inclusive intervals contribute one endpoint each, and zero
can be counted separately. After normalization all five costs vanish. -/
theorem finite_four_band_bound_of_mixed_cores
    (S : AddSubmonoid ℕ) (T : Fin 4→Finset ℕ) (a b : Fin 4→ℕ)
    (n C p₁ p₂ p₃ : ℕ)
    (hB : ∀ j, T j⊆Finset.Icc (a j) (b j))
    (hAB : ∀ j, a j≤b j)
    (hn : n∉S) (hC : b 3≤C)
    (hcover : JSP000299.closedPrefix S C ⊆ insert 0 (T 0∪T 1∪T 2∪T 3))
    (hSeed1 : ∀ z, a 0+a 1+2*a 2+p₁≤z → z+p₁≤b 0+b 1+2*b 2 → z∈S)
    (hSeed2 : ∀ z, 2*a 0+2*a 1+a 2+p₂≤z → z+p₂≤2*b 0+2*b 1+b 2 → z∈S)
    (hSeed3 : ∀ z, a 0+a 1+a 2+a 3+p₃≤z → z+p₃≤b 0+b 1+b 2+b 3 → z∈S)
    (hLeft1 : a 0+a 1+2*a 2+p₁≤n) (hLeft2 : 2*a 0+2*a 1+a 2+p₂≤n)
    (hRight3 : n+p₃≤b 0+b 1+b 2+b 3)
    (hPay1 : 2*p₁≤physicalHoles (T 0) (a 0) (b 0)+physicalHoles (T 1) (a 1) (b 1)+
      2*physicalHoles (T 2) (a 2) (b 2))
    (hPay2 : 2*p₂≤2*physicalHoles (T 0) (a 0) (b 0)+2*physicalHoles (T 1) (a 1) (b 1)+
      physicalHoles (T 2) (a 2) (b 2))
    (hPay3 : 2*p₃≤physicalHoles (T 0) (a 0) (b 0)+physicalHoles (T 1) (a 1) (b 1)+
      physicalHoles (T 2) (a 2) (b 2)+physicalHoles (T 3) (a 3) (b 3)) :
    ((JSP000299.closedPrefix S C).card:ℝ)≤(C:ℝ)-(n:ℝ)/3+5 := by
  let D (j : Fin 4) : ℕ := physicalHoles (T j) (a j) (b j)
  have hr1 : b 0+b 1+2*b 2<n+p₁ := by
    by_contra! h
    exact hn (hSeed1 n hLeft1 h)
  have hr2 : 2*b 0+2*b 1+b 2<n+p₂ := by
    by_contra! h
    exact hn (hSeed2 n hLeft2 h)
  have hl3 : n<a 0+a 1+a 2+a 3+p₃ := by
    by_contra! h
    exact hn (hSeed3 n h hRight3)
  have hr1' : (b 0:ℝ)+(b 1:ℝ)+2*(b 2:ℝ)<(n:ℝ)+(p₁:ℝ) := by exact_mod_cast hr1
  have hr2' : 2*(b 0:ℝ)+2*(b 1:ℝ)+(b 2:ℝ)<(n:ℝ)+(p₂:ℝ) := by exact_mod_cast hr2
  have hl3' : (n:ℝ)<(a 0:ℝ)+(a 1:ℝ)+(a 2:ℝ)+(a 3:ℝ)+(p₃:ℝ) := by exact_mod_cast hl3
  have hPay1' : 2*(p₁:ℝ)≤(D 0:ℝ)+(D 1:ℝ)+2*(D 2:ℝ) := by exact_mod_cast hPay1
  have hPay2' : 2*(p₂:ℝ)≤2*(D 0:ℝ)+2*(D 1:ℝ)+(D 2:ℝ) := by exact_mod_cast hPay2
  have hPay3' : 2*(p₃:ℝ)≤(D 0:ℝ)+(D 1:ℝ)+(D 2:ℝ)+(D 3:ℝ) := by exact_mod_cast hPay3
  have hCenter := centered_budget_of_oriented_trim (N:=(n:ℝ)) (C:=(C:ℝ))
    (b₁:=(b 0:ℝ)) (b₂:=(b 1:ℝ)) (b₃:=(b 2:ℝ)) (b₄:=(b 3:ℝ))
    (d₁:=(D 0:ℝ)) (d₂:=(D 1:ℝ)) (d₃:=(D 2:ℝ)) (d₄:=(D 3:ℝ))
    (by linarith only [hr1']) (by linarith only [hr2']) hl3'.le
    (by exact_mod_cast hC) (Nat.cast_nonneg _) hPay1' hPay2' hPay3'
  have hm (j : Fin 4) : ((T j).card:ℝ)=(b j:ℝ)+1-(a j:ℝ)-(D j:ℝ) := by
    have hcount := physicalHoles_add_card (hB j)
    change D j+(T j).card=b j+1-a j at hcount
    have hsum : D j+(T j).card+a j=b j+1 := by have hj := hAB j; omega
    have hc : (D j:ℝ)+((T j).card:ℝ)+(a j:ℝ)=(b j:ℝ)+1 := by exact_mod_cast hsum
    linarith only [hc]
  have hcard : (JSP000299.closedPrefix S C).card≤
      (T 0).card+(T 1).card+(T 2).card+(T 3).card+1 := by
    calc
      _ ≤ (insert 0 (T 0∪T 1∪T 2∪T 3)).card := Finset.card_le_card hcover
      _ ≤ (T 0∪T 1∪T 2∪T 3).card+1 := Finset.card_insert_le _ _
      _ ≤ (T 0).card+(T 1).card+(T 2).card+(T 3).card+1 := by
        have h1 := Finset.card_union_le (T 0) (T 1)
        have h2 := Finset.card_union_le (T 0∪T 1) (T 2)
        have h3 := Finset.card_union_le (T 0∪T 1∪T 2) (T 3)
        omega
  have hCR : ((JSP000299.closedPrefix S C).card:ℝ)≤
      ((T 0).card:ℝ)+((T 1).card:ℝ)+((T 2).card:ℝ)+((T 3).card:ℝ)+1 := by exact_mod_cast hcard
  rw [hm 0,hm 1,hm 2,hm 3] at hCR
  linarith only [hCR,hCenter]

end JSP000299.Certificates.CentralDense
