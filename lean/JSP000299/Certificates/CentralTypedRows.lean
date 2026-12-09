import JSP000299.Certificates.CentralBaseline
import JSP000299.S8.ThreeLayerBoxCheck

open JSP000299.S8.ThreeLayerBoxes (RawTerms rawValue)
namespace JSP000299.Certificates
namespace CentralTyped

structure Rect where
  H : ℕ
  a : ℕ
  m : ℕ

namespace Rect
def q (r : Rect) (i : ℕ) : ℚ := (i:ℚ)/(r.H:ℚ)
def a0 (r : Rect) : ℚ := r.q r.a
def a1 (r : Rect) : ℚ := r.q (r.a+1)
def m0 (r : Rect) : ℚ := r.q r.m
def m1 (r : Rect) : ℚ := r.q (r.m+1)
def w (r : Rect) : ℚ := max 0 (1-r.a1)
def t (r : Rect) (i : ℕ) : ℚ := 37/9-r.q i
def l (r : Rect) (u v : ℕ) := u*r.a+v*r.m
def h (r : Rect) (u v : ℕ) := u*(r.a+1)+v*(r.m+1)

theorem t_mono (r : Rect) {i j : ℕ} (hij : i≤j) : r.t j≤r.t i := by
  unfold t q
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) _

theorem t_succ (r : Rect) (i : ℕ) : r.t i-r.t (i+1)=1/(r.H:ℚ) := by
  unfold t q
  push_cast
  ring

theorem t_shift (r : Rect) (i j : ℕ) : r.t (i+j)=r.t i-r.q j := by
  unfold t q
  push_cast
  ring

theorem lin_lo (r : Rect) (u v : ℕ) :
    (r.q (r.l u v):ℝ)=(u:ℝ)*(r.a0:ℝ)+(v:ℝ)*(r.m0:ℝ) := by
  norm_num [q,l,a0,m0,Rat.cast_div,Nat.cast_add,Nat.cast_mul]
  ring

theorem lin_hi (r : Rect) (u v : ℕ) :
    (r.q (r.h u v):ℝ)=(u:ℝ)*(r.a1:ℝ)+(v:ℝ)*(r.m1:ℝ) := by
  norm_num [q,h,a1,m1,Rat.cast_div,Nat.cast_add,Nat.cast_mul]
  ring

end Rect

abbrev Profile (r : Rect) (F : ℝ→ℝ) :=
  CentralBaseline F (28/3) (37/9) (r.a0:ℝ) (r.a1:ℝ) (r.m0:ℝ) (r.m1:ℝ) (r.w:ℝ)

inductive Row where
  | mono (i : ℕ)
  | unit (i : ℕ)
  | unitCut (i : ℕ)
  | plateau (i : ℕ)
  | gap (i : ℕ) (three : Bool)
  | early (i : ℕ)
  | apMono (i u v : ℕ)
  | window (u v : ℕ) (I : List ℕ)

namespace Row

def terms (r : Rect) : Row→RawTerms
  | .mono i => [(i+1,1),(i,-1)]
  | .unit i | .unitCut i | .plateau i | .gap i _ => [(i,1),(i+1,-1)]
  | .early i => [(i,-1)]
  | .apMono i u v => [(i+1,1),(i+1+r.l u v,-1),(i,-1),(i+r.h u v,1)]
  | .window u v I => I.flatMap (fun i => [(i,1),(i+r.l u v,-1)])

def rhs (r : Rect) : Row→ℚ
  | .unit _ => 1/(r.H:ℚ)
  | .unitCut i => r.t i-r.a0
  | .early _ => -r.w
  | .window u v _ => r.q (r.h u v)
  | _ => 0

def Good (r : Rect) : Row→Prop
  | .mono _ | .unit _ => True
  | .unitCut i => r.a0≤r.t i
  | .plateau i => r.m1≤r.t (i+1) ∧ r.t i≤37/9-3*r.a1
  | .gap i b =>
      if b then (37/9-r.a0)/3≤r.t (i+1) ∧ r.t i≤10/9
      else (37/9-r.a0)/2≤r.t (i+1) ∧ r.t i≤8/5
  | .early i => 37/9-3*r.a0≤r.t i
  | .apMono _ u v => 0<u+v
  | .window u v I => 0<u+v ∧ (I.all (fun i => decide (0≤r.t i))=true) ∧
      (I.map r.t).sum≤28/3+r.q (r.l u v)

instance (r : Rect) (row : Row) : Decidable (row.Good r) := by
  cases row <;> simp only [Good] <;> first | infer_instance | split <;> infer_instance

private theorem raw_append (x : ℕ→ℝ) (s t : RawTerms) :
    rawValue x (s++t) = rawValue x s + rawValue x t := by
  induction s with
  | nil => simp [rawValue]
  | cons e s ih =>
    rcases e with ⟨i,c⟩
    simp [rawValue,ih,add_assoc]

private theorem raw_apery {r : Rect} {F : ℝ→ℝ} (l : ℕ) (I : List ℕ) :
    rawValue (fun i => F (r.t i:ℝ)) (I.flatMap (fun i => [(i,1),(i+l,-1)]))=
      (I.map (fun i => aperyMass F (r.q l:ℝ) (r.t i:ℝ))).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.flatMap_cons,raw_append,ih,List.map_cons,List.sum_cons,rawValue,
      Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,add_zero,Rect.t_shift,Rat.cast_sub]
    unfold aperyMass
    ring

private theorem cast_map_sum (r : Rect) (I : List ℕ) :
    (((I.map r.t).sum:ℚ):ℝ)=(I.map (fun i => (r.t i:ℝ))).sum := by
  induction I with
  | nil => simp
  | cons i I ih => simp [Rat.cast_add,ih]

theorem sound {r : Rect} {F : ℝ→ℝ} (p : Profile r F) (row : Row) (good : row.Good r) :
    rawValue (fun i => F (r.t i:ℝ)) (row.terms r) ≤ (row.rhs r:ℝ) := by
  have ht (i : ℕ) : (r.t (i+1):ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono (Nat.le_add_right i 1)
  have md (u v : ℕ) (hn : 0<u+v) :
      TrueAperyModulus F (28/3) ((u:ℝ)*p.a+(v:ℝ)*p.m) ∧
      (r.q (r.l u v):ℝ)≤(u:ℝ)*p.a+(v:ℝ)*p.m ∧
      (u:ℝ)*p.a+(v:ℝ)*p.m≤(r.q (r.h u v):ℝ) :=
    ⟨p.trueModulus u v hn,by rw [r.lin_lo]; exact p.modulus_lo u v,by rw [r.lin_hi]; exact p.modulus_hi u v⟩
  cases row with
  | mono i =>
    simp [terms,rhs,rawValue]
    linarith only [p.mono (ht i)]
  | unit i =>
    have h := p.unit _ _ (ht i)
    have hD : (r.t i:ℝ)-(r.t (i+1):ℝ)=((1/(r.H:ℚ):ℚ):ℝ) := by exact_mod_cast r.t_succ i
    simp only [terms,rhs,rawValue,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,add_zero]
    linarith only [h,hD]
  | unitCut i =>
    have h := p.unitCut (r.t (i+1):ℝ) (r.t i:ℝ) (by exact_mod_cast good)
    norm_num [terms,rhs,rawValue,Rat.cast_sub]
    linarith only [h]
  | plateau i =>
    have h := p.beforeTop_box _ _ (by exact_mod_cast good.1) (ht i)
      (by simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using Rat.cast_mono (K:=ℝ) good.2)
    simp [terms,rhs,rawValue,h]
  | gap i b =>
    have H : F (r.t i:ℝ)=F (r.t (i+1):ℝ) := by
      cases b
      · have h' : (37/9-r.a0)/2≤r.t (i+1) ∧ r.t i≤8/5 := good
        exact p.gapTwo_box _ _
          (by simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) h'.1)
          (ht i) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) h'.2)
      · have h' : (37/9-r.a0)/3≤r.t (i+1) ∧ r.t i≤10/9 := good
        exact p.gapThree_box _ _
          (by simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) h'.1)
          (ht i) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) h'.2)
    simp [terms,rhs,rawValue,H]
  | early i =>
    have good' : (37:ℚ)/9-3*r.a0≤r.t i := good
    have h := p.early_box (r.t i:ℝ)
      (by simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using Rat.cast_mono (K:=ℝ) good')
    simp [terms,rhs,rawValue]
    linarith only [h]
  | apMono i u v =>
    obtain ⟨hm,hl,hr⟩ := md u v good
    have h := uncertainModulus_mono p.mono hm hl hr (ht i)
    unfold aperyMass at h
    have hL : (r.t (i+1+r.l u v):ℝ)=(r.t (i+1):ℝ)-(r.q (r.l u v):ℝ) := by rw [r.t_shift (i+1),Rat.cast_sub]
    have hR : (r.t (i+r.h u v):ℝ)=(r.t i:ℝ)-(r.q (r.h u v):ℝ) := by rw [r.t_shift i,Rat.cast_sub]
    simp only [terms,rhs,rawValue,Rat.cast_one,Rat.cast_neg,Rat.cast_zero,one_mul,neg_one_mul,add_zero,hL,hR]
    linarith only [h]
  | window u v I =>
    obtain ⟨hm,hl,hr⟩ := md u v good.1
    have hnon : ∀ t∈I.map (fun i => (r.t i:ℝ)),0≤t := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      have hn := (List.all_eq_true.mp good.2.1) i hi
      exact_mod_cast (of_decide_eq_true hn)
    have hs := Rat.cast_mono (K:=ℝ) good.2.2
    rw [cast_map_sum] at hs
    have h := uncertainModulus_window p.mono hm hl hr (I.map (fun i => (r.t i:ℝ))) hnon
      (by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using hs)
    simpa only [terms,raw_apery,rhs,List.map_map,Function.comp_def] using h

end Row
end CentralTyped
end JSP000299.Certificates
