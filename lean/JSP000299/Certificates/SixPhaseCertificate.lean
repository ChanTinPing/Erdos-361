import JSP000299.Certificates.SixPhaseRows

open scoped BigOperators

namespace JSP000299.Certificates

structure SixPhaseCertificate (m n Q g : ℕ) where
  rows : Fin m→SixPhaseRow n Q
  weight : Fin m→ℚ
  measured : List (Fin n)
  low : ℚ
  high : ℚ

namespace SixPhaseCertificate

variable {m n Q g : ℕ}

def objectiveTerms (d : SixPhaseCertificate m n Q g) : SparseTerms n :=
  d.measured.map (fun i => (i,1))

def affine (d : SixPhaseCertificate m n Q g) : AffineDual m n where
  coeff j := (d.rows j).terms.coeff
  betaCoeff j := (d.rows j).slopeQ
  rhs j := (d.rows j).rhs g d.low d.high
  weight := d.weight
  objective i := d.objectiveTerms.coeff i
  low := d.low
  high := d.high

def Verified (d : SixPhaseCertificate m n Q g) (bound : ℚ) : Prop :=
  0<Q ∧ 0≤d.low ∧ (∀ i : Fin n, d.high≤PhysicalPhaseRow.topQ (Q:=Q) i d.high) ∧
    (∀ j, (d.rows j).Valid g d.low d.high) ∧ d.affine.Verified bound

instance (d : SixPhaseCertificate m n Q g) (bound : ℚ) : Decidable (d.Verified bound) := by
  unfold Verified
  infer_instance

private theorem value_map_ones (z : ℕ→ℝ) (I : List (Fin n)) :
    SparseTerms.value (z ∘ Fin.val) (I.map (fun i => (i,(1:ℚ)))) =
      (I.map (z ∘ Fin.val)).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.map_cons,SparseTerms.value,Rat.cast_one,one_mul,ih,List.sum_cons]

theorem sound {d : SixPhaseCertificate m n Q g} {bound : ℚ} (v : d.Verified bound)
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {β : ℝ}
    (hl : (d.low:ℝ)≤β) (hr : β≤(d.high:ℝ))
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F β g)
    (hp : TruePhaseProfile (28/3) (37/9) β Q (aperyMass F β ∘ phaseTime (37/9) β Q))
    (mono : Monotone (aperyMass F β)) (hzero : F (37/9-6*β)=0) :
    (d.measured.map ((aperyMass F β ∘ phaseTime (37/9) β Q) ∘ Fin.val)).sum≤(bound:ℝ) := by
  let z := aperyMass F β ∘ phaseTime (37/9) β Q
  have hβ : 0≤β := (by exact_mod_cast v.2.1 : (0:ℝ)≤(d.low:ℝ)).trans hl
  have hT (i : Fin n) : β≤phaseTime (37/9) β Q i.val := by
    have h := Rat.cast_mono (K:=ℝ) (v.2.2.1 i)
    have hH : (d.high:ℝ)≤phaseTime (37/9) (d.high:ℝ) Q i.val := by
      simpa [PhysicalPhaseRow.topQ,phaseTime,Rat.cast_sub,Rat.cast_div,Rat.cast_mul] using h
    have hMul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg i.val)) (Nat.cast_nonneg Q)
    exact hr.trans (hH.trans (sub_le_sub_left hMul _))
  have hF : d.affine.Feasible β (z ∘ Fin.val) := by
    refine ⟨hl,hr,fun i => hp.nonneg i.val,fun i => hp.period i.val,?_⟩
    intro j
    have H := SixPhaseRow.real_valid (d.rows j) (v.2.2.2.1 j) hl hr v.1 hβ p src hp hT mono hzero
    simpa [affine,SparseTerms.dot_eq_value,Function.comp_def,z] using H
  have H := AffineDual.sound v.2.2.2.2 hF
  have he : d.affine.value (z ∘ Fin.val)=(d.measured.map (z ∘ Fin.val)).sum := by
    unfold AffineDual.value
    change (∑ i,(SparseTerms.coeff d.objectiveTerms i:ℝ)*(z ∘ Fin.val) i)=_
    rw [SparseTerms.dot_eq_value]
    exact value_map_ones z d.measured
  exact he ▸ H

end SixPhaseCertificate
end JSP000299.Certificates
