import JSP000299.RealAperyRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace JSP000299
open Certificates

/-- Closed rational chamber with nonnegative integer row coefficients
and rational weights cancelling every individual layer exactly. -/
structure NaturalLayerDual (m L : ℕ) where
  coeff : Fin m → Fin L → ℕ
  weight : Fin m → ℚ
  low : ℚ
  high : ℚ

namespace NaturalLayerDual

variable {m L : ℕ}

def Valid (d : NaturalLayerDual m L) (N C : ℚ) : Prop :=
  (∀ j, 0≤d.weight j) ∧
  (∀ i, ∑ j, d.weight j * (d.coeff j i:ℚ) = 1) ∧
  (∀ j, ∑ i, (d.coeff j i:ℚ)*(C-(i.val:ℚ)*d.low) ≤ N+d.low) ∧
  (∑ j, d.weight j)*d.high ≤ 1

instance (d : NaturalLayerDual m L) (N C : ℚ) : Decidable (d.Valid N C) := by
  unfold Valid
  infer_instance

private theorem layer_row_inequality (F : ℝ→ℝ) {N C a : ℝ} (hA : TrueAperyModulus F N a)
    (d : Fin L→ℕ) (hth : ∀ i : Fin L, 0≤C-(i.val:ℝ)*a)
    (hbud : (∑ i, (d i:ℝ)*(C-(i.val:ℝ)*a))≤N+a) :
    (∑ i, (d i:ℝ)*aperyMass F a (C-(i.val:ℝ)*a))≤a := by
  let r := List.ofFn (fun i : Fin L => (d i,C-(i.val:ℝ)*a))
  have h := real_apery_row_bound F hA r (by
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    rw [←hi]
    exact hth i) (by simpa only [r,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using hbud)
  simpa only [r,List.map_ofFn,List.sum_ofFn,Function.comp_apply] using h

private theorem layer_total (F : ℝ→ℝ) (C a : ℝ) (L : ℕ) :
    (∑ i : Fin L, aperyMass F a (C-(i.val:ℝ)*a))=F C-F (C-(L:ℝ)*a) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,aperyMass,show C-(L:ℝ)*a-a=C-((L:ℝ)+1)*a by ring]
    ring

/-- Kernel soundness of an exact small-chamber dual on genuine Apéry
profiles. The checker assumes only the real cutoff geometry and no
independent model of the row inequalities. -/
theorem sound (d : NaturalLayerDual m L) (N C : ℚ) (hd : d.Valid N C)
    (F : ℝ→ℝ) (a : ℝ) (hA : TrueAperyModulus F (N:ℝ) a)
    (hlo : (L:ℝ)*a≤(C:ℝ)) (hhi : (C:ℝ)≤((L:ℝ)+1)*a)
    (hz : ∀ t≤a, F t=0)
    (hAlo : (d.low:ℝ)≤a) (hAhi : a≤(d.high:ℝ)) :
    F (C:ℝ)≤1 := by
  let x (i : Fin L) := aperyMass F a ((C:ℝ)-(i.val:ℝ)*a)
  have hw (j : Fin m) : 0≤(d.weight j:ℝ) := by exact_mod_cast hd.1 j
  have hth (i : Fin L) : 0≤(C:ℝ)-(i.val:ℝ)*a := by
    have H : (i.val:ℝ)≤(L:ℝ) := by exact_mod_cast i.isLt.le
    have HM := mul_le_mul_of_nonneg_right H hA.positive.le
    linarith only [HM,hlo]
  have hrow (j : Fin m) : (∑ i, (d.coeff j i:ℝ)*x i)≤a := by
    apply layer_row_inequality F hA (d.coeff j) hth
    have HL : (∑ i, (d.coeff j i:ℝ)*((C:ℝ)-(i.val:ℝ)*(d.low:ℝ)))≤(N:ℝ)+(d.low:ℝ) := by
      exact_mod_cast hd.2.2.1 j
    have HD : (∑ i, (d.coeff j i:ℝ)*((C:ℝ)-(i.val:ℝ)*a))≤
        (∑ i, (d.coeff j i:ℝ)*((C:ℝ)-(i.val:ℝ)*(d.low:ℝ))) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left hAlo (by positivity)) _) (by positivity))
    exact HD.trans (HL.trans (by linarith only [hAlo]))
  have hweighted := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hw j))
  have lhs :
      (∑ j : Fin m, (d.weight j:ℝ)*(∑ i, (d.coeff j i:ℝ)*x i))=(∑ i, x i) := by
    calc
      _=(∑ i : Fin L, ∑ j : Fin m, ((d.weight j:ℝ)*(d.coeff j i:ℝ))*x i) := by
           simp only [Finset.mul_sum,mul_assoc]
           rw [Finset.sum_comm]
      _=(∑ i, x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_mul]
        have hcol : (∑ j : Fin m, (d.weight j:ℝ)*(d.coeff j i:ℝ))=1 := by exact_mod_cast hd.2.1 i
        rw [hcol,one_mul]
  rw [lhs,←Finset.sum_mul] at hweighted
  have hsum : 0≤∑ j : Fin m, (d.weight j:ℝ) := Finset.sum_nonneg (fun j _ => hw j)
  have H := mul_le_mul_of_nonneg_left hAhi hsum
  have H' : (∑ j : Fin m, (d.weight j:ℝ))*(d.high:ℝ)≤1 := by exact_mod_cast hd.2.2.2
  have htotal := hweighted.trans (H.trans H')
  change (∑ i : Fin L, aperyMass F a ((C:ℝ)-(i.val:ℝ)*a))≤1 at htotal
  rw [layer_total,hz ((C:ℝ)-(L:ℝ)*a) (by nlinarith only [hhi]),sub_zero] at htotal
  exact htotal

end NaturalLayerDual
end JSP000299
