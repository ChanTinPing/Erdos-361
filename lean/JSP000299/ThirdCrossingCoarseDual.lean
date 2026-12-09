import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace JSP000299.ThirdCrossing

structure LinearArc where
  constant : ℚ
  multiplicity : ℚ
  width : ℚ

def LinearArc.add (x y : LinearArc) : LinearArc :=
  ⟨x.constant+y.constant,x.multiplicity+y.multiplicity,x.width+y.width⟩

def LinearArc.scale (q : ℚ) (x : LinearArc) : LinearArc :=
  ⟨q*x.constant,q*x.multiplicity,q*x.width⟩

def LinearArc.sub (x y : LinearArc) : LinearArc := x.add (y.scale (-1))

def LinearArc.eval (x : LinearArc) (A D : ℝ) : ℝ :=
  (x.constant:ℝ)+(x.multiplicity:ℝ)*A+(x.width:ℝ)*D

@[simp] theorem LinearArc.eval_add (x y : LinearArc) (A D : ℝ) :
    (x.add y).eval A D=x.eval A D+y.eval A D := by
  simp only [add,eval,Rat.cast_add]
  ring

@[simp] theorem LinearArc.eval_scale (x : LinearArc) (q : ℚ) (A D : ℝ) :
    (x.scale q).eval A D=(q:ℝ)*x.eval A D := by
  simp only [scale,eval,Rat.cast_mul]
  ring

@[simp] theorem LinearArc.eval_sub (x y : LinearArc) (A D : ℝ) :
    (x.sub y).eval A D=x.eval A D-y.eval A D := by
  simp only [sub,eval_add,eval_scale,Rat.cast_neg,Rat.cast_one]
  ring

def arcConstant (q : ℚ) : LinearArc := ⟨q,0,0⟩
def arcA : LinearArc := ⟨0,1,0⟩
def arcD : LinearArc := ⟨0,0,1⟩

def coarseRows (m v : ℕ) (b3 b4 : Bool) : Fin 9 → LinearArc :=
  let q := (v:ℚ)/(m:ℚ)
  let N := arcConstant (55/3)
  let r := N.sub (arcA.scale 5)
  let s := r.sub arcD
  let t := (r.add arcA).sub (arcD.scale 2)
  let X := arcD.scale (1-(2*(v:ℚ)-1)/(m:ℚ))
  let mid := (arcA.sub arcD).scale q
  let endRow (k : ℚ) (b : Bool) := if b then t.sub (r.scale (1/k)) else (r.scale (1/k)).sub s
  ![(arcConstant (67/12)).sub (arcA.add arcD),
    arcA.sub (arcConstant 3),
    (N.sub (arcA.scale 4)).sub (arcConstant 6),
    arcD.sub (arcConstant 2),
    ((arcA.scale 5).add (arcD.scale 4)).sub (N.add (arcConstant 6)),
    (arcD.scale q).sub (arcConstant 1),
    (X.add mid).sub (arcConstant 1),
    (X.add (endRow 3 b3)).sub (arcConstant 1),
    (X.add (endRow 4 b4)).sub (arcConstant 1)]

def CoarseDualValid (m v : ℕ) (b3 b4 : Bool) (w : Fin 9→ℕ) : Prop :=
  let rows := coarseRows m v b3 b4
  (∑ j : Fin 9, (w j:ℚ)*(rows j).multiplicity)=0 ∧
  (∑ j : Fin 9, (w j:ℚ)*(rows j).width)=0 ∧
  (∑ j : Fin 9, (w j:ℚ)*(rows j).constant)≤0 ∧
  ∃ j : Fin 9, j.val≠0 ∧ 0<w j

instance (m v : ℕ) (b3 b4 : Bool) (w : Fin 9→ℕ) : Decidable (CoarseDualValid m v b3 b4 w) := by
  unfold CoarseDualValid
  infer_instance

/-- An exact nonnegative affine cancellation rules out simultaneously
strict inequalities. An exact zero residual, not just a negative one,
is allowed because a certified positive weight uses a strict row. -/
theorem coarse_dual_sound {m v : ℕ} {b3 b4 : Bool} {w : Fin 9→ℕ}
    (h : CoarseDualValid m v b3 b4 w) {A D : ℝ}
    (hweak : 0≤(coarseRows m v b3 b4 0).eval A D)
    (hstrict : ∀ j : Fin 9, j.val≠0 → 0<(coarseRows m v b3 b4 j).eval A D) : False := by
  let rows := coarseRows m v b3 b4
  have hA : (∑ j : Fin 9, (w j:ℝ)*((rows j).multiplicity:ℝ))=0 := by exact_mod_cast h.1
  have hD : (∑ j : Fin 9, (w j:ℝ)*((rows j).width:ℝ))=0 := by exact_mod_cast h.2.1
  have hc : (∑ j : Fin 9, (w j:ℝ)*((rows j).constant:ℝ))≤0 := by exact_mod_cast h.2.2.1
  obtain ⟨j,hj,hw⟩ := h.2.2.2
  have hrow (j : Fin 9) : 0≤(rows j).eval A D := by
    by_cases hz : j.val=0
    · have he : j=0 := Fin.ext hz
      subst j
      exact hweak
    · exact (hstrict j hz).le
  have hp : 0 < ∑ i : Fin 9, (w i:ℝ)*(rows i).eval A D := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrow i))
    exact ⟨j,Finset.mem_univ _,mul_pos (by exact_mod_cast hw) (hstrict j hj)⟩
  simp only [LinearArc.eval,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul] at hp
  rw [hA,hD,zero_mul,zero_mul,add_zero,add_zero] at hp
  exact not_lt_of_ge hc hp

end JSP000299.ThirdCrossing
