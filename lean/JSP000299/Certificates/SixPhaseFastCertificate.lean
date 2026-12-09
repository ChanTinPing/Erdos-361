import JSP000299.Certificates.SixPhaseCertificate

open scoped BigOperators

namespace JSP000299.Certificates.SixPhaseCertificate

variable {m n Q g : ℕ}

private def place (i : Fin n) (c : ℚ) : SparseTerms n → SparseTerms n
  | [] => [(i,c)]
  | (j,t)::s => if i=j then (j,c+t)::s else (j,t)::place i c s

private def coalesce : SparseTerms n → SparseTerms n
  | [] => []
  | (i,c)::s => place i c (coalesce s)

private theorem coeff_place (s : SparseTerms n) (i k : Fin n) (c : ℚ) :
    (place i c s).coeff k=(if i=k then c else 0)+s.coeff k := by
  induction s with
  | nil => simp [place,SparseTerms.coeff]
  | cons q s ih =>
    obtain ⟨j,t⟩ := q
    by_cases h : i=j
    · subst j
      by_cases e : i=k <;> simp [place,e,SparseTerms.coeff,add_assoc]
    · simp [place,h,SparseTerms.coeff,ih,add_left_comm]

private theorem coeff_coalesce (s : SparseTerms n) (i : Fin n) :
    (coalesce s).coeff i=s.coeff i := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    obtain ⟨k,c⟩ := q
    simp [coalesce,coeff_place,SparseTerms.coeff,ih]

private theorem coeff_append (s t : SparseTerms n) (i : Fin n) :
    (s++t : SparseTerms n).coeff i=s.coeff i+t.coeff i := by
  induction s with
  | nil => simp [SparseTerms.coeff]
  | cons q s ih =>
    obtain ⟨j,c⟩ := q
    simp [SparseTerms.coeff,ih,add_assoc]

private theorem coeff_mul (s : SparseTerms n) (i : Fin n) (c : ℚ) :
    SparseTerms.coeff (s.map (fun t => (t.1,c*t.2))) i=c*s.coeff i := by
  induction s with
  | nil => simp [SparseTerms.coeff]
  | cons q s ih =>
    obtain ⟨j,w⟩ := q
    by_cases h : j=i <;> simp [SparseTerms.coeff,ih,h,mul_add]

private theorem coeff_neg (s : SparseTerms n) (i : Fin n) :
    SparseTerms.coeff (s.map (fun t => (t.1,-t.2))) i=-(s.coeff i) := by
  simpa only [neg_one_mul] using coeff_mul s i (-1:ℚ)

private theorem coeff_flatten (s : List (SparseTerms n)) (i : Fin n) :
    SparseTerms.coeff s.flatten i=(s.map (fun p => p.coeff i)).sum := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [List.flatten,coeff_append,ih]

/-- Each weighted sparse term is visited once up to the size of the support.
Coefficients are accumulated rather than rescanning every full row for
every column. No external numerical value is assumed. -/
def fastResidual (d : SixPhaseCertificate m n Q g) : SparseTerms n :=
  coalesce ((List.ofFn (fun j : Fin m =>
    (d.rows j).terms.map (fun t => (t.1,d.weight j*t.2)))).flatten ++
    d.objectiveTerms.map (fun t => (t.1,(-1:ℚ)*t.2)))

private theorem coeff_fastResidual (d : SixPhaseCertificate m n Q g) (i : Fin n) :
    (d.fastResidual).coeff i=d.affine.column i-d.affine.objective i := by
  unfold fastResidual
  rw [coeff_coalesce,coeff_append,coeff_flatten,List.map_ofFn,List.sum_ofFn]
  simp [coeff_mul,coeff_neg,AffineDual.column,affine,sub_eq_add_neg]

private theorem coeff_nonneg (s : SparseTerms n)
    (hs : s.all (fun t => decide (0≤t.2))=true) (i : Fin n) : 0≤s.coeff i := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    obtain ⟨j,c⟩ := p
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact add_nonneg (by split <;> simp_all) (ih hs.2)

def fastUpper (d : SixPhaseCertificate m n Q g) : ℚ :=
  d.affine.combinedRhs+
    max (-d.affine.combinedBeta*d.low) (-d.affine.combinedBeta*d.high)

/-- The fast test applies to certificates whose weighted sparse rows
already dominate every objective coefficient. The geometric tests and
the two affine endpoints remain those of the original checker. -/
def FastVerified (d : SixPhaseCertificate m n Q g) (bound : ℚ) : Prop :=
  0<Q ∧ 0≤d.low ∧ (∀ i : Fin n, d.high≤PhysicalPhaseRow.topQ (Q:=Q) i d.high) ∧
    (∀ j, (d.rows j).Valid g d.low d.high) ∧
    (∀ j, 0≤d.weight j) ∧ (d.fastResidual.all (fun p => decide (0≤p.2))=true) ∧
    d.fastUpper≤bound

instance (d : SixPhaseCertificate m n Q g) (bound : ℚ) : Decidable (d.FastVerified bound) := by
  unfold FastVerified
  infer_instance

theorem FastVerified.toVerified {d : SixPhaseCertificate m n Q g} {bound : ℚ}
    (h : d.FastVerified bound) : d.Verified bound := by
  obtain ⟨hQ,hL,hT,hR,hW,hN,hU⟩ := h
  refine ⟨hQ,hL,hT,hR,hW,?_⟩
  have hm (i : Fin n) : d.affine.missing i=0 := by
    have hc := coeff_nonneg _ hN i
    rw [coeff_fastResidual] at hc
    exact max_eq_left (sub_nonpos.mpr (sub_nonneg.mp hc))
  have hs : (∑ i, d.affine.missing i)=0 := by simp [hm]
  rw [AffineDual.upper,AffineDual.residualSlope,hs,zero_sub]
  exact hU

end JSP000299.Certificates.SixPhaseCertificate
