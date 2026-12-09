import JSP000299.Certificates.CentralTypedRows
import Mathlib.Data.List.Sort

open JSP000299.S8.ThreeLayerBoxes (RawTerms rawValue)
namespace JSP000299.Certificates.CentralTyped
namespace FastInt

abbrev Terms := List (ℕ×ℤ)

def value (x : ℕ→ℝ) : Terms→ℝ
  | [] => 0
  | (i,c)::ts => (c:ℝ)*x i+value x ts

def rowTerms (r : Rect) (a : Row) : Terms :=
  (a.terms r).map (fun p => (p.1,p.2.num))

theorem rowValue_eq (r : Rect) (a : Row) (x : ℕ→ℝ) :
    value x (rowTerms r a)=rawValue x (a.terms r) := by
  cases a with
  | window u v I =>
    induction I with
    | nil => rfl
    | cons i I ih => simpa [rowTerms,Row.terms,value,rawValue] using ih 
  | _ => simp [rowTerms,Row.terms,value,rawValue]

def rowRhs (r : Rect) : Row→ℤ
  | .unit _ => 9
  | .unitCut i => 37*(r.H:ℤ)-9*i-9*r.a
  | .early _ => -9*max 0 ((r.H:ℤ)-r.a-1)
  | .window u v _ => 9*(r.h u v:ℤ)
  | _ => 0

theorem rhs_eq (r : Rect) (h : 0<r.H) (a : Row) :
    (rowRhs r a:ℝ)=9*(r.H:ℝ)*(a.rhs r:ℝ) := by
  have H : (r.H:ℝ)≠0 := by exact_mod_cast h.ne'
  have Hp : (0:ℝ)≤9*(r.H:ℝ) := by positivity
  cases a with
  | early i =>
    norm_num [rowRhs,Row.rhs,Rect.w,Rect.a1,Rect.q,Rat.cast_max,Rat.cast_sub,Rat.cast_div,
      Rat.cast_neg,Int.cast_max,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    have HE : (9:ℝ)*r.H*(1-((r.a:ℝ)+1)/r.H)=9*((r.H:ℝ)-r.a-1) := by
      field_simp [H]
      <;> ring
    rw [mul_max_of_nonneg _ _ (show 0≤(9:ℝ) by norm_num),mul_max_of_nonneg _ _ Hp,mul_zero,mul_zero,HE]
  | _ =>
    norm_num [rowRhs,Row.rhs,Rect.t,Rect.q,Rect.a0,Rat.cast_sub,Rat.cast_div,Int.cast_mul,
      Int.cast_sub,Int.cast_natCast] <;> field_simp [H] <;> ring

def weighted (r : Rect) (D : ℕ) (ys : List (Row×ℤ)) : Terms :=
  ys.flatMap fun (a,w) => ((rowTerms r a).filter (fun p => p.1<D)).map (fun (i,c) => (i,w*c))

def mergeLast (i : ℕ) (c : ℤ) : Terms→Terms
  | [] => [(i,c)]
  | (j,d)::s => if i=j then mergeLast i (c+d) s else (i,c)::mergeLast j d s

def merge : Terms→Terms
  | [] => []
  | (i,c)::s => mergeLast i c s

def residual (r : Rect) (D : ℕ) (scale : ℤ) (ys : List (Row×ℤ)) : Terms :=
  merge (List.insertionSort (fun p q : ℕ×ℤ=>p.1≤q.1) ((0,-scale)::weighted r D ys))

def weightedRhs (r : Rect) (ys : List (Row×ℤ)) : ℤ :=
  (ys.map (fun (a,w) => w*rowRhs r a)).sum

private theorem value_append (x : ℕ→ℝ) (s t : Terms) :
    value x (s++t)=value x s+value x t := by
  induction s with
  | nil => simp [value]
  | cons e s ih => rcases e with ⟨i,c⟩; simp [value,ih,add_assoc]

private theorem value_scale (x : ℕ→ℝ) (w : ℤ) (s : Terms) :
    value x (s.map (fun (i,c)=>(i,w*c)))=(w:ℝ)*value x s := by
  induction s with
  | nil => simp [value]
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp only [List.map_cons,value,Int.cast_mul,ih]
    ring

private theorem value_filter {x : ℕ→ℝ} {D : ℕ} (hx : ∀ i≥D,x i=0) (s : Terms) :
    value x (s.filter (fun p=>p.1<D))=value x s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    by_cases hi : i<D
    · simp [hi,value,ih]
    · simp [hi,value,ih,hx i (le_of_not_gt hi)]

private theorem value_perm {x : ℕ→ℝ} {s t : Terms} (e : s.Perm t) :
    value x s=value x t := by
  induction e with
  | nil => rfl
  | cons e h ih => rcases e with ⟨i,c⟩; simp [value,ih]
  | swap a b l => rcases a with ⟨i,c⟩; rcases b with ⟨j,d⟩; simp [value,add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem value_mergeLast (x : ℕ→ℝ) (i : ℕ) (w : ℤ) (s : Terms) :
    value x (mergeLast i w s)=(w:ℝ)*x i+value x s := by
  induction s generalizing i w with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨j,c⟩
    by_cases h : i=j
    · subst j; simp [mergeLast,ih,value,add_mul,add_assoc]
    · simp [mergeLast,h,ih,value]

private theorem value_merge (x : ℕ→ℝ) (s : Terms) : value x (merge s)=value x s := by
  cases s with
  | nil => rfl
  | cons e s => rcases e with ⟨i,c⟩; exact value_mergeLast x i c s

private theorem value_residual (r : Rect) (D : ℕ) (s : ℤ) (ys : List (Row×ℤ)) (x : ℕ→ℝ) :
    value x (residual r D s ys)=value x (weighted r D ys)-(s:ℝ)*x 0 := by
  rw [residual,value_merge,value_perm (List.perm_insertionSort _ _)]
  simp [value,sub_eq_add_neg,add_comm]

private theorem value_nonneg (x : ℕ→ℝ) (hx : ∀ i,0≤x i) (s : Terms)
    (hs : s.all (fun p => decide (0≤p.2))=true) : 0≤value x s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact add_nonneg (mul_nonneg (by exact_mod_cast hs.1) (hx i)) (ih hs.2)

theorem weighted_le {r : Rect} {D : ℕ} {F : ℝ→ℝ}
    (p : Profile r F) (hH : 0<r.H) (hD : r.t D≤r.a0) (ys : List (Row×ℤ))
    (hg : ys.all (fun p=>decide (p.1.Good r) && decide (0≤p.2))=true) :
    (9*(r.H:ℝ))*value (fun i=>F (r.t i:ℝ)) (weighted r D ys)≤(weightedRhs r ys:ℝ) := by
  have hz (i : ℕ) (hi : D ≤ i) : F (r.t i:ℝ)=0 :=
    p.belowMin_lo _ (by exact_mod_cast (r.t_mono hi).trans hD)
  induction ys with
  | nil => simp [value,weighted,weightedRhs]
  | cons e ys ih =>
    rcases e with ⟨a,w⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    have hw : (0:ℝ)≤(w:ℝ) := by exact_mod_cast hg.1.2
    have hh := mul_le_mul_of_nonneg_left (a.sound p hg.1.1) hw
    have hmul := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤9*r.H by positivity)
    have ha : (9*(r.H:ℝ))*((w:ℝ)*rawValue (fun i=>F (r.t i:ℝ)) (a.terms r))≤(w:ℝ)*(rowRhs r a:ℝ) := by
      rw [rhs_eq r hH a]
      nlinarith only [hmul]
    change (9*(r.H:ℝ))*value (fun i=>F (r.t i:ℝ))
      ((((rowTerms r a).filter (fun p=>p.1<D)).map (fun (i,c)=>(i,w*c)))++weighted r D ys) ≤
      ((w*rowRhs r a+weightedRhs r ys:ℤ):ℝ)
    rw [value_append,value_scale,value_filter hz,rowValue_eq,Int.cast_add,Int.cast_mul,mul_add]
    exact add_le_add ha (ih hg.2)

def Verified (r : Rect) (D : ℕ) (s : ℤ) (ys : List (Row×ℤ)) : Prop :=
  0<r.H ∧ 0<s ∧ r.t D≤r.a0 ∧
  ys.all (fun p=>decide (p.1.Good r) && decide (0≤p.2))=true ∧
  (residual r D s ys).all (fun p=>decide (0≤p.2))=true ∧
  weightedRhs r ys≤9*(r.H:ℤ)*s

instance (r : Rect) (D : ℕ) (s : ℤ) (ys : List (Row×ℤ)) :
    Decidable (Verified r D s ys) := by unfold Verified; infer_instance

theorem bound {r : Rect} {D : ℕ} {s : ℤ} {ys : List (Row×ℤ)} (v : Verified r D s ys)
    {F : ℝ→ℝ} (p : Profile r F) : F (37/9)≤1 := by
  obtain ⟨hH,hs,hD,hg,hc,hr⟩ := v
  let x : ℕ→ℝ := fun i=>F (r.t i:ℝ)
  have hh := value_nonneg x (fun i=>p.nonneg _) _ hc
  rw [value_residual] at hh
  have hL := weighted_le p hH hD ys hg
  change 9*(r.H:ℝ)*value x (weighted r D ys)≤(weightedRhs r ys:ℝ) at hL
  have hS : (9*(r.H:ℝ))*x 0*(s:ℝ)≤(9*(r.H:ℝ))*(s:ℝ) := by
    have he : (weightedRhs r ys:ℝ)≤(9*(r.H:ℝ))*(s:ℝ) := by exact_mod_cast hr
    have H := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) (show (0:ℝ)≤9*r.H by positivity)
    nlinarith only [H,hL,he]
  have hs' : (0:ℝ)<(s:ℝ) := by exact_mod_cast hs
  have hH' : (0:ℝ)<9*(r.H:ℝ) := mul_pos (by norm_num) (by exact_mod_cast hH)
  have hX : x 0≤1 := by
    have H := (le_of_mul_le_mul_right hS hs')
    have H' : x 0*(9*(r.H:ℝ))≤1*(9*(r.H:ℝ)) := by linarith only [H,mul_comm (x 0) (9*(r.H:ℝ))]
    exact le_of_mul_le_mul_right H' hH'
  simpa [x,Rect.t,Rect.q,Rat.cast_div,Rat.cast_sub] using hX

end FastInt
end JSP000299.Certificates.CentralTyped
