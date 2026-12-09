import JSP000299.ThirdCrossingCoarseTable
import JSP000299.ThirdCrossingRows

open scoped BigOperators
namespace JSP000299.ThirdCrossing

private theorem eval_const (q : ℚ) (A D : ℝ) :
    (arcConstant q).eval A D=(q:ℝ) := by simp [arcConstant,LinearArc.eval]

private theorem eval_A (A D : ℝ) : arcA.eval A D=A := by simp [arcA,LinearArc.eval]
private theorem eval_D (A D : ℝ) : arcD.eval A D=D := by simp [arcD,LinearArc.eval]

/-- The small-quotient route needs only the integer number of occupied
cosets and Kneser's two-fold aperiodic growth, not any enumeration of
actual subsets of the quotient. -/
theorem no_outer_lift_small_index {A D w V : ℝ} {m v : ℕ}
    (hm0 : 3≤m) (hm1 : m≤34) (hm5 : m≠5)
    (hv0 : 12*m≤31*v) (hv1 : 2*v≤m)
    (hbad : 1<w) (h3 : 3*w≤A) (h4 : 4*A+6*w≤targetR)
    (h5 : targetR≤5*A+4*D-6*w) (hD : 2*w≤D) (hB : A+D≤capR)
    (hfull : w≤((v:ℝ)/(m:ℝ))*D)
    (hM : V≤((v:ℝ)/(m:ℝ))*(A-D))
    (hE3 : let r := targetR-5*A
      V≤max (r/3-(r-D)) ((r+A-2*D)-r/3))
    (hE4 : let r := targetR-5*A
      V≤max (r/4-(r-D)) ((r+A-2*D)-r/4))
    (hExt : w≤(1-(2*(v:ℝ)-1)/(m:ℝ))*D+V) : False := by
  let q : ℝ := (v:ℝ)/(m:ℝ)
  let r := targetR-5*A
  let s := r-D
  let t := r+A-2*D
  let X := (1-(2*(v:ℝ)-1)/(m:ℝ))*D
  let E (k : ℝ) (flag : Bool) := if flag then t-r/k else r/k-s
  have hT : targetR=55/3 := rfl
  have hC : capR=67/12 := rfl
  have H (b3 b4 : Bool) (hb3 : V≤E 3 b3) (hb4 : V≤E 4 b4) : False := by
    obtain ⟨f,hf⟩ := exists_coarse_arc_dual m v b3 b4 hm0 hm1 hm5 hv0 hv1
    refine coarse_dual_sound hf (A:=A) (D:=D) ?_ ?_
    · norm_num [coarseRows,eval_const,eval_A,eval_D]
      linarith only [hB,hC]
    · intro j hj
      have ha : 3<A := by linarith only [h3,hbad]
      have h4' : 0<targetR-4*A-6 := by linarith only [h4,hbad]
      have h2' : 2<D := by linarith only [hD,hbad]
      have h5' : 0<5*A+4*D-(targetR+6) := by linarith only [h5,hbad]
      have hf : 1<q*D := hbad.trans_le hfull
      have hmf : 1<X+q*(A-D) := hbad.trans_le (hExt.trans (add_le_add (le_refl X) hM))
      have hxp3 : 1<X+E 3 b3 := hbad.trans_le (hExt.trans (add_le_add (le_refl X) hb3))
      have hxp4 : 1<X+E 4 b4 := hbad.trans_le (hExt.trans (add_le_add (le_refl X) hb4))
      fin_cases j <;> norm_num at hj
      all_goals try norm_num [coarseRows,eval_const,eval_A,eval_D,Rat.cast_div]
      · linarith only [ha]
      · linarith only [h4',hT]
      · linarith only [h2']
      · linarith only [h5',hT]
      · dsimp only [q] at hf
        linarith only [hf]
      · dsimp only [q,X] at hmf
        linarith only [hmf]
      · cases b3 <;> norm_num [E,s,t,r,X,hT,coarseRows,eval_const,eval_A,eval_D,Rat.cast_div] at hxp3 ⊢ <;>
          linarith only [hxp3]
      · cases b4 <;> norm_num [E,s,t,r,X,hT,coarseRows,eval_const,eval_A,eval_D,Rat.cast_div] at hxp4 ⊢ <;>
          linarith only [hxp4]
  have E3 : V≤max (E 3 false) (E 3 true) := hE3
  have E4 : V≤max (E 4 false) (E 4 true) := hE4
  rcases le_total (E 3 false) (E 3 true) with h|h
  · rw [max_eq_right h] at E3
    rcases le_total (E 4 false) (E 4 true) with j|j
    · rw [max_eq_right j] at E4
      exact H true true E3 E4
    · rw [max_eq_left j] at E4
      exact H true false E3 E4
  · rw [max_eq_left h] at E3
    rcases le_total (E 4 false) (E 4 true) with j|j
    · rw [max_eq_right j] at E4
      exact H false true E3 E4
    · rw [max_eq_left j] at E4
      exact H false false E3 E4

end JSP000299.ThirdCrossing
