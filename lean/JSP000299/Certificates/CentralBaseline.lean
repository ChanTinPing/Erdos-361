import JSP000299.Certificates.CentralRules

/-!
# Mathematical inputs for the ordinary central 37/84 rectangle rows

The prefix already represents the physical limiting semigroup counts. This
interface separates the full real prefix profile from the grid projection.
The maximum/missing bands and the early lower bound are analytic inputs, not
arbitrary inequalities indexed by the certificate.
-/

namespace JSP000299.Certificates

structure CentralBaseline (F : ℝ → ℝ) (N C a0 a1 m0 m1 W : ℝ) where
  a : ℝ
  m : ℝ
  a_bounds : a0 ≤ a ∧ a ≤ a1
  m_bounds : m0 ≤ m ∧ m ≤ m1
  mono : Monotone F
  nonneg : ∀ t, 0 ≤ F t
  cap : ∀ t, t ≤ C → F t ≤ C
  unit : ∀ s t, s ≤ t → F t - F s ≤ t - s
  belowMin : ∀ t, t ≤ a → F t = 0
  beforeTop : ∀ s t, m ≤ s → s ≤ t → t ≤ C - 3*a → F t = F s
  gapThree : ∀ s t, (C-a)/3 ≤ s → s ≤ t → t ≤ 10/9 → F t = F s
  gapTwo : ∀ s t, (C-a)/2 ≤ s → s ≤ t → t ≤ 8/5 → F t = F s
  early : W ≤ F (C - 3*a)
  trueModulus : ∀ i j : ℕ, 0 < i+j →
    TrueAperyModulus F N ((i : ℝ)*a + (j : ℝ)*m)

namespace CentralBaseline

variable {F : ℝ → ℝ} {N C a0 a1 m0 m1 W : ℝ}
  (h : CentralBaseline F N C a0 a1 m0 m1 W)
include h

theorem belowMin_lo (t : ℝ) (ht : t ≤ a0) : F t = 0 :=
  h.belowMin t (ht.trans h.a_bounds.1)

theorem unitCut (s t : ℝ) (ht : a0 ≤ t) :
    F t - F s ≤ t - a0 := by
  have hu := h.unit a0 t ht
  rw [h.belowMin_lo a0 le_rfl] at hu
  linarith only [hu,h.nonneg s]

theorem beforeTop_box (s t : ℝ) (hs : m1 ≤ s) (hst : s ≤ t) (ht : t ≤ C - 3*a1) :
    F t = F s :=
  h.beforeTop s t (h.m_bounds.2.trans hs) hst (ht.trans (by linarith [h.a_bounds.2]))

theorem gapThree_box (s t : ℝ) (hs : (C-a0)/3 ≤ s) (hst : s ≤ t) (ht : t ≤ 10/9) :
    F t = F s :=
  h.gapThree s t ((by linarith [h.a_bounds.1] : (C-h.a)/3 ≤ (C-a0)/3).trans hs) hst ht

theorem gapTwo_box (s t : ℝ) (hs : (C-a0)/2 ≤ s) (hst : s ≤ t) (ht : t ≤ 8/5) :
    F t = F s :=
  h.gapTwo s t ((by linarith [h.a_bounds.1] : (C-h.a)/2 ≤ (C-a0)/2).trans hs) hst ht

theorem early_box (t : ℝ) (ht : C - 3*a0 ≤ t) : W ≤ F t :=
  h.early.trans (h.mono ((by linarith [h.a_bounds.1] : C - 3*h.a ≤ C - 3*a0).trans ht))

theorem modulus_lo (i j : ℕ) :
    (i : ℝ)*a0 + (j : ℝ)*m0 ≤ (i : ℝ)*h.a + (j : ℝ)*h.m :=
  add_le_add (mul_le_mul_of_nonneg_left h.a_bounds.1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h.m_bounds.1 (Nat.cast_nonneg _))

theorem modulus_hi (i j : ℕ) :
    (i : ℝ)*h.a + (j : ℝ)*h.m ≤ (i : ℝ)*a1 + (j : ℝ)*m1 :=
  add_le_add (mul_le_mul_of_nonneg_left h.a_bounds.2 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h.m_bounds.2 (Nat.cast_nonneg _))

end CentralBaseline
end JSP000299.Certificates
