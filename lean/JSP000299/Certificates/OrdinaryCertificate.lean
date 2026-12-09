import JSP000299.Certificates.OrdinaryRows

open scoped BigOperators

namespace JSP000299.Certificates

structure OrdinaryCertificate (m n : ℕ) where
  rows : Fin m → OrdinaryRow n
  weights : Fin m → ℚ
  low : ℚ
  high : ℚ

namespace OrdinaryCertificate

variable {m n : ℕ}

def affine (d : OrdinaryCertificate m n) : AffineDual m n where
  coeff j := (d.rows j).terms.coeff
  betaCoeff j := (d.rows j).betaCoeff
  rhs j := (d.rows j).rhs d.low d.high
  weight := d.weights
  objective := fun _ => 1
  low := d.low
  high := d.high

def Verified (d : OrdinaryCertificate m n) (bound : ℚ) : Prop :=
  (∀ j, (d.rows j).Valid d.low d.high) ∧ d.affine.Verified bound

instance (d : OrdinaryCertificate m n) (bound : ℚ) : Decidable (d.Verified bound) := by
  unfold Verified
  infer_instance

theorem sound {d : OrdinaryCertificate m n} {bound : ℚ} (hc : d.Verified bound)
    {β : ℝ} {x : Fin n → ℝ} (hl : (d.low:ℝ) ≤ β) (hr : β ≤ (d.high:ℝ))
    (p : OrdinaryProfile β x) : (∑ i, x i) ≤ (bound:ℝ) := by
  have hf : d.affine.Feasible β x := by
    refine ⟨hl,hr,p.nonneg,p.periodCap,?_⟩
    intro j
    simpa only [affine,SparseTerms.dot_eq_value] using (d.rows j).sound (hc.1 j) hl hr p
  simpa [affine,AffineDual.value] using AffineDual.sound hc.2 hf

end OrdinaryCertificate

end JSP000299.Certificates
