import JSP000299.Certificates.LastCrossingThreeMiddleRows
import Mathlib.Data.List.Sort

namespace JSP000299.Certificates.LastCrossingThreeBoxes

local notation "C₀" => ((37 : ℝ)/9)

def Covered (r : Rect) : Prop :=
  ∀ {F : ℝ→ℝ} {A B : ℝ}, r.contains A B → Profile F A B → F C₀≤1

/-- Only the true grid columns strictly above the checked zero threshold
are retained. The operation stays on a sparse list throughout. -/
def weighted (r : Rect) (D : ℕ) (xs : List (Row×ℚ)) : RawTerms :=
  xs.flatMap fun (row,w) => ((row.terms r).filter (fun p => p.1<D)).map (fun (i,v) => (i,w*v))

def mergeLast (i : ℕ) (c : ℚ) : RawTerms → RawTerms
  | [] => [(i,c)]
  | (j,d)::s => if i=j then mergeLast i (c+d) s else (i,c)::mergeLast j d s

def merge : RawTerms → RawTerms
  | [] => []
  | (i,c)::s => mergeLast i c s

def residualList (r : Rect) (D : ℕ) (target : Bool) (xs : List (Row×ℚ)) : RawTerms :=
  merge (List.insertionSort (fun p q : ℕ×ℚ => p.1≤q.1) ((0,-(if target then 1 else 0))::weighted r D xs))

def sparseRhs (r : Rect) (xs : List (Row×ℚ)) : ℚ :=
  (xs.map (fun (row,w) => w*row.rhs r)).sum

private theorem raw_append (x : ℕ→ℝ) (s t : RawTerms) :
    rawValue x (s++t) = rawValue x s + rawValue x t := by
  induction s with
  | nil => simp [rawValue]
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp [rawValue,ih,add_assoc]

private theorem raw_scale (x : ℕ→ℝ) (w : ℚ) (s : RawTerms) :
    rawValue x (s.map (fun (i,c) => (i,w*c))) = (w:ℝ)*rawValue x s := by
  induction s with
  | nil => simp [rawValue]
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp only [List.map_cons,rawValue,Rat.cast_mul,ih]
    ring

private theorem raw_filter {x : ℕ→ℝ} {D : ℕ} (hx : ∀ i, D ≤ i → x i=0)
    (s : RawTerms) : rawValue x (s.filter (fun p => p.1<D)) = rawValue x s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    by_cases hi : i<D
    · simp [hi,rawValue,ih]
    · simp [hi,rawValue,ih,hx i (le_of_not_gt hi)]

private theorem raw_perm {x : ℕ→ℝ} {s t : RawTerms} (e : s.Perm t) :
    rawValue x s = rawValue x t := by
  induction e with
  | nil => rfl
  | cons e h ih =>
    rcases e with ⟨i,c⟩
    simp [rawValue,ih]
  | swap a b l =>
    rcases a with ⟨i,c⟩
    rcases b with ⟨j,d⟩
    simp [rawValue,add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem raw_mergeLast (x : ℕ→ℝ) (i : ℕ) (w : ℚ) (s : RawTerms) :
    rawValue x (mergeLast i w s) = (w:ℝ)*x i + rawValue x s := by
  induction s generalizing i w with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨j,c⟩
    by_cases h : i=j
    · subst j
      simp [mergeLast,ih,rawValue,add_mul,add_assoc]
    · simp [mergeLast,h,ih,rawValue]

private theorem raw_merge (x : ℕ→ℝ) (s : RawTerms) : rawValue x (merge s) = rawValue x s := by
  cases s with
  | nil => rfl
  | cons e s =>
    rcases e with ⟨i,c⟩
    exact raw_mergeLast x i c s

theorem raw_residual (r : Rect) (D : ℕ) (target : Bool) (xs : List (Row×ℚ)) (x : ℕ→ℝ) :
    rawValue x (residualList r D target xs) = rawValue x (weighted r D xs) -
      (if target then x 0 else 0) := by
  rw [residualList,raw_merge,raw_perm (List.perm_insertionSort _ _)]
  cases target <;> simp [rawValue,sub_eq_add_neg,add_comm]

private theorem raw_nonneg (x : ℕ→ℝ) (hx : ∀ i, 0≤x i)
    (s : RawTerms) (hs : s.all (fun p => decide (0≤p.2)) = true) : 0 ≤ rawValue x s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hc : (0:ℝ)≤(c:ℝ) := by exact_mod_cast hs.1
    exact add_nonneg (mul_nonneg hc (hx i)) (ih hs.2)

theorem weighted_bound {r : Rect} {D : ℕ} {F : ℝ→ℝ} {A B : ℝ}
    (hb : r.contains A B) (h : Profile F A B) (hD : r.t D≤r.a0)
    (xs : List (Row×ℚ)) (hc : xs.all (fun p => p.1.good r && decide (0≤p.2)) = true) :
    rawValue (fun i => F (r.t i:ℝ)) (weighted r D xs)≤(sparseRhs r xs:ℝ) := by
  have hz (i : ℕ) (hi : D ≤ i) : F (r.t i:ℝ)=0 := by
    apply h.vanish
    exact (show (r.t i:ℝ)≤(r.a0:ℝ) by exact_mod_cast (r.t_mono hi).trans hD).trans hb.1
  induction xs with
  | nil => simp [weighted,sparseRhs,rawValue]
  | cons e xs ih =>
    rcases e with ⟨s,w⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hw : (0:ℝ)≤(w:ℝ) := by exact_mod_cast hc.1.2
    have hh := mul_le_mul_of_nonneg_left (s.sound h hb hc.1.1) hw
    change rawValue (fun i => F (r.t i:ℝ))
      ((((s.terms r).filter (fun p => p.1<D)).map (fun (i,v) => (i,w*v))) ++ weighted r D xs) ≤
        (((w*s.rhs r+sparseRhs r xs : ℚ)):ℝ)
    rw [raw_append,raw_scale,raw_filter hz,Rat.cast_add,Rat.cast_mul]
    exact add_le_add hh (ih hc.2)

def ListVerified (r : Rect) (D : ℕ) (target : Bool) (xs : List (Row×ℚ)) : Prop :=
  r.t D≤r.a0 ∧ xs.all (fun p => p.1.good r && decide (0≤p.2)) = true ∧
    (residualList r D target xs).all (fun p => decide (0≤p.2)) = true ∧
    (if target then sparseRhs r xs≤1 else sparseRhs r xs<0)

instance (r : Rect) (D : ℕ) (target : Bool) (xs : List (Row×ℚ)) :
    Decidable (ListVerified r D target xs) := by
  cases target <;> unfold ListVerified <;> infer_instance

theorem covers_of_list {r : Rect} {D : ℕ} {target : Bool} {xs : List (Row×ℚ)}
    (hv : ListVerified r D target xs) : Covered r := by
  intro F A B hb hp
  obtain ⟨hD,hr,hc,hR⟩ := hv
  let x : ℕ→ℝ := fun i => F (r.t i:ℝ)
  have hs := raw_nonneg x (fun i => hp.nonneg _) _ hc
  rw [raw_residual] at hs
  have hh := weighted_bound hb hp hD xs hr
  cases target
  · change sparseRhs r xs<0 at hR
    have hzero : (sparseRhs r xs:ℝ)<0 := by exact_mod_cast hR
    simp only [Bool.false_eq_true,if_false,sub_zero] at hs
    change 0≤rawValue (fun i => F (r.t i:ℝ)) (weighted r D xs) at hs
    linarith only [hs,hh,hzero]
  · change sparseRhs r xs≤1 at hR
    have hOne : (sparseRhs r xs:ℝ)≤1 := by exact_mod_cast hR
    simp only [if_true] at hs
    have hscore : x 0≤1 := by linarith only [hs,hh,hOne]
    simpa [x,Rect.t,Rect.q] using hscore

end JSP000299.Certificates.LastCrossingThreeBoxes
