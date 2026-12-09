import JSP000299.S8.ThreeLayerBoxInputs
import JSP000299.Certificates.FastSparse

/-! Generic tagged rows for the two genuine high-top three-layer branches of S8. -/
namespace JSP000299.S8
open Certificates

namespace ThreeLayerBoxes

structure Rect where
  H : ℕ
  al : ℕ
  au : ℕ
  bl : ℕ
  bu : ℕ

def Rect.q (r : Rect) (i : ℕ) : ℚ := (i : ℚ) / r.H
def Rect.t (r : Rect) (i : ℕ) : ℚ := 59/14 - r.q i
def Rect.a0 (r : Rect) := r.q r.al
def Rect.a1 (r : Rect) := r.q r.au
def Rect.b0 (r : Rect) := r.q r.bl
def Rect.b1 (r : Rect) := r.q r.bu
def Rect.mass (r : Rect) : ℚ := 47/84-r.a1/3
def Rect.lo (r : Rect) (k : Fin 6) : ℕ :=
  ![r.al,r.bl,2*r.al,r.al+r.bl,2*r.bl,3*r.al] k
def Rect.hi (r : Rect) (k : Fin 6) : ℕ :=
  ![r.au,r.bu,2*r.au,r.au+r.bu,2*r.bu,3*r.au] k
def period (A B : ℝ) (k : Fin 6) : ℝ := ![A,B,2*A,A+B,2*B,3*A] k
def Rect.contains (r : Rect) (A B : ℝ) : Prop :=
  (r.a0:ℝ)≤A ∧ A≤(r.a1:ℝ) ∧ (r.b0:ℝ)≤B ∧ B≤(r.b1:ℝ)

structure Profile (mid : Bool) (F : ℝ→ℝ) (A B : ℝ) : Prop where
  mono : Monotone F
  lip : ∀ s t, s≤t → F t-F s≤t-s
  nonneg : ∀ t, 0≤F t
  vanish : ∀ t≤A, F t=0
  inputs : ThreeLayerBoxInputs F A B
  primary : mid = true → F 3 = F (gapD A)
  secondary : mid = true → F (A+8/21) = F (3/2)

theorem Rect.q_add (r : Rect) (i j : ℕ) : r.q (i+j) = r.q i + r.q j := by
  simp [Rect.q,add_div]
theorem Rect.q_mul (r : Rect) (i j : ℕ) : r.q (i*j) = i * r.q j := by
  simp [Rect.q,mul_div_assoc]

theorem Rect.t_shift (r : Rect) (i j : ℕ) :
    ((r.t (i+j):ℚ):ℝ) = (r.t i:ℝ) - (r.q j:ℝ) := by
  rw [Rect.t,r.q_add]
  push_cast
  unfold Rect.t
  push_cast
  ring

theorem Rect.t_mono (r : Rect) {i j : ℕ} (h : i≤j) : r.t j≤r.t i := by
  unfold Rect.t Rect.q
  have h' : (i:ℚ)≤j := by exact_mod_cast h
  exact sub_le_sub_left (div_le_div_of_nonneg_right h' (by positivity)) _

private theorem mod_bounds {r : Rect} {A B : ℝ} (h : r.contains A B) (k : Fin 6) :
    (r.q (r.lo k):ℝ)≤period A B k ∧ period A B k≤(r.q (r.hi k):ℝ) := by
  rcases h with ⟨al,au,bl,bu⟩
  unfold Rect.a0 at al
  unfold Rect.a1 at au
  unfold Rect.b0 at bl
  unfold Rect.b1 at bu
  fin_cases k <;> simp [Rect.lo,Rect.hi,period,Rect.q_add,Rect.q_mul] <;>
    constructor <;> push_cast <;> linarith only [al,au,bl,bu]

private theorem mod_true {mid : Bool} {F : ℝ→ℝ} {A B : ℝ}
    (h : Profile mid F A B) (k : Fin 6) : TrueAperyModulus F targetR (period A B k) := by
  apply h.inputs.moduli
  fin_cases k <;> simp [period]

inductive Row where
  | mono (i j : ℕ)
  | unit (i j : ℕ)
  | capacity (k : Fin 6) (i : ℕ)
  | transport (k : Fin 6) (i j : ℕ)
  | early (i j : ℕ)
  | primary (i j : ℕ)
  | secondary (i j : ℕ)
  | mass (i : ℕ) (w : ℚ)
  | window (k : Fin 6) (is : List ℕ)

def Row.good (r : Rect) (mid : Bool) : Row → Bool
  | .mono i j | .transport _ i j => decide (i≤j)
  | .unit i j => decide (i≤j ∧ r.a0≤r.t i)
  | .capacity .. => true
  | .early i j => decide (r.b1≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤59/14-2*r.a1)
  | .primary i j =>
      mid && decide (135/28-3*r.a0/2≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤3)
  | .secondary i j =>
      mid && decide (3/2≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤r.a0+8/21)
  | .mass i w => decide (59/14-2*r.a0≤r.t i ∧ w≤r.mass)
  | .window k is =>
      is.all (fun i => decide (0≤r.t i)) && decide ((is.map r.t).sum ≤ 10+r.q (r.lo k))

abbrev RawTerms := List (ℕ×ℚ)
def rawValue (x : ℕ→ℝ) : RawTerms → ℝ
  | [] => 0
  | (i,c)::xs => (c:ℝ)*x i + rawValue x xs

def Row.terms (r : Rect) : Row → RawTerms
  | .mono i j => [(j,1),(i,-1)]
  | .unit i j | .early i j | .primary i j | .secondary i j => [(i,1),(j,-1)]
  | .capacity k i => [(i,1),(i+r.lo k,-1)]
  | .transport k i j => [(j,1),(j+r.lo k,-1),(i,-1),(i+r.hi k,1)]
  | .mass i _ => [(i,-1)]
  | .window k is => is.flatMap (fun i => [(i,1),(i+r.lo k,-1)])

def Row.rhs (r : Rect) : Row → ℚ
  | .unit i j => min (r.q j-r.q i) (r.t i-r.a0)
  | .capacity k _ | .window k _ => r.q (r.hi k)
  | .mass _ w => -w
  | _ => 0

private theorem cast_sum (is : List ℕ) (t : ℕ→ℚ) :
    (( (is.map t).sum : ℚ):ℝ) = (is.map (fun i => (t i : ℝ))).sum := by
  induction is with
  | nil => simp
  | cons i is ih => simp [ih]

private theorem window_value (r : Rect) (F : ℝ→ℝ) (k : Fin 6) (is : List ℕ) :
    rawValue (fun i => F (r.t i:ℝ)) (Row.terms r (.window k is)) =
      ((is.map (fun i => (r.t i:ℝ))).map (aperyMass F (r.q (r.lo k):ℝ))).sum := by
  induction is with
  | nil => simp [Row.terms,rawValue]
  | cons i is ih =>
    change rawValue (fun i => F (r.t i:ℝ))
      ((i,1)::(i+r.lo k,-1)::Row.terms r (.window k is)) = _
    simp only [List.map_cons,List.sum_cons,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,
      neg_one_mul,Rect.t_shift,← ih,aperyMass]
    ring

theorem Row.sound {r : Rect} {mid : Bool} {F : ℝ→ℝ} {A B : ℝ}
    (h : Profile mid F A B) (hb : r.contains A B) (row : Row) (hr : row.good r mid = true) :
    rawValue (fun i => F (r.t i:ℝ)) (row.terms r) ≤ (row.rhs r:ℝ) := by
  rcases hb with ⟨al,au,bl,bu⟩
  have mods (k : Fin 6) := mod_bounds (r:=r) (A:=A) (B:=B) ⟨al,au,bl,bu⟩ k
  cases row with
  | mono i j =>
    have hij : i≤j := of_decide_eq_true hr
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hij
    have hh := h.mono ht
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [hh]
  | unit i j =>
    have hg : i≤j ∧ r.a0≤r.t i := of_decide_eq_true hr
    have hij := hg.1
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hij
    have eq : (r.t i:ℝ)-(r.t j:ℝ)=(r.q j:ℝ)-(r.q i:ℝ) := by
      simp [Rect.t]
    have hh := h.lip _ _ ht
    rw [eq] at hh
    have ha : (r.a0:ℝ)≤(r.t i:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hg.2
    have hv := h.vanish _ al
    have hl := h.lip _ _ ha
    rw [hv,sub_zero] at hl
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,
      neg_one_mul,add_zero,Rat.cast_min,Rat.cast_sub]
    exact le_min (by linarith only [hh]) (by linarith only [hl,h.nonneg (r.t j:ℝ)])
  | capacity k i =>
    have hh := uncertainModulus_capacity h.mono (mod_true h k) (mods k).1 (mods k).2 (r.t i:ℝ)
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,
      add_zero,Rect.t_shift]
    unfold aperyMass at hh
    linarith only [hh]
  | transport k i j =>
    have hij : i≤j := of_decide_eq_true hr
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hij
    have hh := uncertainModulus_translate h.mono (mod_true h k) (mods k).1 (mods k).2 ht
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,
      add_zero,Rect.t_shift,Rat.cast_zero]
    linarith only [hh]
  | early i j =>
    have hg : r.b1≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤59/14-2*r.a1 := of_decide_eq_true hr
    have hi : (r.t i:ℝ)≤capR-2*A := by
      have ht : (r.t i:ℝ)≤59/14-2*(r.a1:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hg.2.2
      change (r.t i:ℝ)≤59/14-2*A
      linarith only [au,ht]
    have hj : B≤(r.t j:ℝ) := bu.trans (by exact_mod_cast hg.1)
    have H := (h.mono hi).trans (h.inputs.plateau.le.trans (h.mono hj))
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [H]
  | primary i j =>
    simp only [Row.good,Bool.and_eq_true,decide_eq_true_eq] at hr
    have hj : gapD A≤(r.t j:ℝ) := by
      have ht : (135:ℝ)/28-3*(r.a0:ℝ)/2≤(r.t j:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.2.1
      unfold gapD
      linarith only [al,ht]
    have hi : (r.t i:ℝ)≤3 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.2.2.2
    have H := (h.mono hi).trans ((h.primary hr.1).le.trans (h.mono hj))
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [H]
  | secondary i j =>
    simp only [Row.good,Bool.and_eq_true,decide_eq_true_eq] at hr
    have hj : (3:ℝ)/2≤(r.t j:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.2.1
    have hi : (r.t i:ℝ)≤A+8/21 := by
      have ht : (r.t i:ℝ)≤(r.a0:ℝ)+8/21 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.2.2.2
      linarith only [al,ht]
    have H := (h.mono hi).trans ((h.secondary hr.1).le.trans (h.mono hj))
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [H]
  | mass i w =>
    have hg : 59/14-2*r.a0≤r.t i ∧ w≤r.mass := of_decide_eq_true hr
    have hg' : (59:ℝ)/14-2*(r.a0:ℝ)≤(r.t i:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hg.1
    have hw : (w:ℝ)≤47/84-(r.a1:ℝ)/3 := by unfold Rect.mass at hg; simpa using (Rat.cast_le (K:=ℝ)).mpr hg.2
    have hm := h.mono (show capR-2*A≤(r.t i:ℝ) by
      change (59:ℝ)/14-2*A≤(r.t i:ℝ)
      linarith only [hg',al])
    have H := h.inputs.earlyMass
    simp [Row.terms,Row.rhs,rawValue,Rect.mass]
    linarith only [hm,H,au,hw]
  | window k is =>
    simp only [Row.good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hr
    rw [window_value,Row.rhs]
    refine uncertainModulus_window h.mono (mod_true h k) (mods k).1 (mods k).2 _ ?_ ?_
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact_mod_cast (hr.1 i hi)
    · rw [← cast_sum]
      change (((is.map r.t).sum:ℚ):ℝ)≤10+(r.q (r.lo k):ℝ)
      exact_mod_cast hr.2

end ThreeLayerBoxes
end JSP000299.S8
