import JSP000299.Certificates.OuterRules
import JSP000299.Certificates.SparseDual
import Mathlib.Tactic.Ring

namespace JSP000299.Certificates

variable {n : ℕ}

noncomputable def ordinaryTime (β : ℝ) (i : Fin n) : ℝ :=
  37/9 - (i.val : ℝ) * β

/-- Only the three true profile laws needed for all 240 ordinary 8..16 cells,
in addition to nonnegativity and the actual-period capacity. -/
structure OrdinaryProfile (β : ℝ) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  periodCap : ∀ i, x i ≤ β
  span : ∀ i, x i + ((i.val : ℝ)+1)*β ≤ 37/9
  window : ∀ I : List (Fin n), 2 ≤ I.length →
    (I.map (ordinaryTime β)).sum ≤ 28/3 + β → (I.map x).sum ≤ β
  endpoint : ∀ (i : Fin n) (k : ℕ), 3 ≤ k →
    x i ≤ max ((28:ℝ)/(3*k)-β) (ordinaryTime β i-(28:ℝ)/(3*k))

inductive OrdinaryRow (n : ℕ) where
  | window (I : List (Fin n))
  | span (i : Fin n)
  | endpointLow (i : Fin n) (k : ℕ)
  | endpointHigh (i : Fin n) (k : ℕ)
  | lower
  | upper

namespace OrdinaryRow

def terms : OrdinaryRow n → SparseTerms n
  | .window I => I.map fun i => (i,1)
  | .span i | .endpointLow i _ | .endpointHigh i _ => [(i,1)]
  | .lower | .upper => []

def betaCoeff : OrdinaryRow n → ℚ
  | .window _ | .lower => -1
  | .upper | .endpointLow _ _ => 1
  | .span i => (i.val:ℚ)+1
  | .endpointHigh i _ => i.val

def rhs (lo hi : ℚ) : OrdinaryRow n → ℚ
  | .window _ => 0
  | .span _ => 37/9
  | .endpointLow _ k => 28/(3*k)
  | .endpointHigh _ k => 37/9 - 28/(3*k)
  | .lower => -lo
  | .upper => hi

def spends (I : List (Fin n)) (β : ℚ) : ℚ :=
  (I.map fun i => 37/9 - (i.val:ℚ)*β).sum

def endLow (k : ℕ) (β : ℚ) : ℚ := 28/(3*k)-β
def endHigh (i : Fin n) (k : ℕ) (β : ℚ) : ℚ := 37/9 - (i.val:ℚ)*β - 28/(3*k)

def Valid (lo hi : ℚ) : OrdinaryRow n → Prop
  | .window I => 2 ≤ I.length ∧ spends I lo ≤ 28/3+lo
  | .endpointLow i k => 3 ≤ k ∧ endHigh i k lo ≤ endLow k lo ∧ endHigh i k hi ≤ endLow k hi
  | .endpointHigh i k => 3 ≤ k ∧ endLow k lo ≤ endHigh i k lo ∧ endLow k hi ≤ endHigh i k hi
  | .span _ | .lower | .upper => True

instance (lo hi : ℚ) (r : OrdinaryRow n) : Decidable (r.Valid lo hi) := by
  cases r <;> unfold Valid <;> infer_instance

private theorem windowTerms (I : List (Fin n)) (x : Fin n → ℝ) :
    SparseTerms.value x (terms (.window I)) = (I.map x).sum := by
  induction I with
  | nil => simp [terms,SparseTerms.value]
  | cons j I ih =>
    change (↑(1 : ℚ) : ℝ) * x j + SparseTerms.value x (terms (.window I)) =
      x j + (I.map x).sum
    simp only [Rat.cast_one, one_mul, ih]

private theorem spendsCast (I : List (Fin n)) (b : ℚ) :
    ((spends I b : ℚ) : ℝ) = (I.map (ordinaryTime (b:ℝ))).sum := by
  induction I with
  | nil => simp [spends]
  | cons j I ih =>
    have eq : spends (j::I) b = (37/9 - (j.val:ℚ)*b) + spends I b := rfl
    rw [eq, Rat.cast_add, ih]
    norm_num [ordinaryTime, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div]

private theorem time_mono {β γ : ℝ} (h : β ≤ γ) (i : Fin n) :
    ordinaryTime γ i ≤ ordinaryTime β i := by
  unfold ordinaryTime
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _

private theorem totalTime_mono {β γ : ℝ} (h : β ≤ γ) (I : List (Fin n)) :
    (I.map (ordinaryTime γ)).sum ≤ (I.map (ordinaryTime β)).sum := by
  induction I with
  | nil => simp
  | cons j I ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (time_mono h j) ih

private theorem affine_dom {b lo hi a u c v : ℝ} (hl : lo ≤ b) (hr : b ≤ hi)
    (h1 : a-u*lo ≤ c-v*lo) (h2 : a-u*hi ≤ c-v*hi) : a-u*b ≤ c-v*b := by
  rcases le_total u v with h | h
  · have h' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)
    linarith only [h2,h',show (v-u)*hi=v*hi-u*hi by ring,
      show (v-u)*b=v*b-u*b by ring]
  · have h' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    linarith only [h1,h',show (u-v)*lo=u*lo-v*lo by ring,
      show (u-v)*b=u*b-v*b by ring]

theorem sound (r : OrdinaryRow n) {lo hi : ℚ} {β : ℝ} {x : Fin n → ℝ}
    (hr : r.Valid lo hi) (hl : (lo:ℝ) ≤ β) (hu : β ≤ (hi:ℝ))
    (p : OrdinaryProfile β x) :
    SparseTerms.value x r.terms + (r.betaCoeff:ℝ)*β ≤ (r.rhs lo hi:ℝ) := by
  cases r with
  | window I =>
    rw [windowTerms]
    have hq : (spends I lo:ℝ) ≤ ((28/3+lo:ℚ):ℝ) := by exact_mod_cast hr.2
    rw [spendsCast] at hq
    norm_num [Rat.cast_add,Rat.cast_div] at hq
    have hbudget : (28:ℝ)/3 + (lo:ℝ) ≤ 28/3 + β := by linarith only [hl]
    have h := (totalTime_mono hl I).trans (hq.trans hbudget)
    have hp := p.window I hr.1 h
    simp [betaCoeff,rhs]
    linarith only [hp]
  | span i => simpa [terms,SparseTerms.value,betaCoeff,rhs] using p.span i
  | lower => simp [terms,SparseTerms.value,betaCoeff,rhs]; linarith only [hl]
  | upper => simpa [terms,SparseTerms.value,betaCoeff,rhs] using hu
  | endpointLow i k =>
    rcases hr with ⟨hk,ha,hb⟩
    have ha' : (37:ℝ)/9 - (28:ℝ)/(3*k) - (i.val:ℝ)*(lo:ℝ) ≤
        (28:ℝ)/(3*k) - 1*(lo:ℝ) := by
      have h : (endHigh i k lo:ℝ) ≤ (endLow k lo:ℝ) := by exact_mod_cast ha
      norm_num [endHigh,endLow,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
      linarith only [h]
    have hb' : (37:ℝ)/9 - (28:ℝ)/(3*k) - (i.val:ℝ)*(hi:ℝ) ≤
        (28:ℝ)/(3*k) - 1*(hi:ℝ) := by
      have h : (endHigh i k hi:ℝ) ≤ (endLow k hi:ℝ) := by exact_mod_cast hb
      norm_num [endHigh,endLow,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
      linarith only [h]
    have h := affine_dom hl hu ha' hb'
    have hp := p.endpoint i k hk
    have h' : ordinaryTime β i-(28:ℝ)/(3*k) ≤ (28:ℝ)/(3*k)-β := by
      unfold ordinaryTime
      linarith only [h]
    rw [max_eq_left h'] at hp
    norm_num [terms,SparseTerms.value,betaCoeff,rhs,Rat.cast_div,Rat.cast_mul]
    linarith only [hp]
  | endpointHigh i k =>
    rcases hr with ⟨hk,ha,hb⟩
    have ha' : (28:ℝ)/(3*k) - 1*(lo:ℝ) ≤
        (37:ℝ)/9 - (28:ℝ)/(3*k) - (i.val:ℝ)*(lo:ℝ) := by
      have h : (endLow k lo:ℝ) ≤ (endHigh i k lo:ℝ) := by exact_mod_cast ha
      norm_num [endHigh,endLow,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
      linarith only [h]
    have hb' : (28:ℝ)/(3*k) - 1*(hi:ℝ) ≤
        (37:ℝ)/9 - (28:ℝ)/(3*k) - (i.val:ℝ)*(hi:ℝ) := by
      have h : (endLow k hi:ℝ) ≤ (endHigh i k hi:ℝ) := by exact_mod_cast hb
      norm_num [endHigh,endLow,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] at h ⊢
      linarith only [h]
    have h := affine_dom hl hu ha' hb'
    have hp := p.endpoint i k hk
    have h' : (28:ℝ)/(3*k)-β ≤ ordinaryTime β i-(28:ℝ)/(3*k) := by
      unfold ordinaryTime
      linarith only [h]
    rw [max_eq_right h'] at hp
    norm_num [ordinaryTime,terms,SparseTerms.value,betaCoeff,rhs,Rat.cast_sub,Rat.cast_div,
      Rat.cast_mul] at *
    linarith only [hp]

end OrdinaryRow
end JSP000299.Certificates
