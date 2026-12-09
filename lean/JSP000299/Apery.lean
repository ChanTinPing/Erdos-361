import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

open scoped Pointwise

namespace JSP000299

/-- Filling by a positive element of the monoid in the same residue class. -/
theorem target_mem_of_modEq (S : AddSubmonoid ℕ) {a x n : ℕ}
    (ha : a ∈ S) (hx : x ∈ S) (hxn : x ≤ n) (hmod : x ≡ n [MOD a]) :
    n ∈ S := by
  have hadd : ∀ k : ℕ, a * k ∈ S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ]
        exact S.add_mem ih ha
  have hdiv : x / a ≤ n / a := Nat.div_le_div_right hxn
  have heq : x + a * (n / a - x / a) = n := by
    calc
      x + a * (n / a - x / a) =
          (x % a + a * (x / a)) + a * (n / a - x / a) :=
        congrArg (fun y : ℕ => y + a * (n / a - x / a)) (Nat.mod_add_div x a).symm
      _ = n := by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hdiv, show x % a = n % a from hmod,
          Nat.mod_add_div]
  exact heq ▸ S.add_mem hx (hadd _)

/-- Below `n+a`, a representative of the target's residue can be filled up
to `n` rather than just to a larger congruent target. -/
theorem le_target_of_modEq_and_lt {a n x : ℕ} (hx : x < n + a)
    (hmod : x ≡ n [MOD a]) : x ≤ n := by
  by_contra! hnx
  have hd : a ∣ x - n := (Nat.modEq_iff_dvd' hnx.le).mp hmod.symm
  have ha : a ≤ x - n := Nat.le_of_dvd (by omega) hd
  omega

/-- Residues of the monoid elements in the closed prefix `[0, T]`.
No minimality assumption on the modulus is built into the definition. -/
noncomputable def aperyPrefix (S : AddSubmonoid ℕ) (a T : ℕ) : Finset (ZMod a) := by
  classical
  exact ((Finset.Icc 0 T).filter (· ∈ S)).image (fun x : ℕ => (x : ZMod a))

/-- Minkowski sum of the Apéry-prefix residue sets at the chosen thresholds. -/
noncomputable def aperySum (S : AddSubmonoid ℕ) (a : ℕ) : List ℕ → Finset (ZMod a) :=
  fun Ts => by
    classical
    exact Ts.foldr (fun T R => aperyPrefix S a T + R) {0}

theorem aperySum_mem_has_witness (S : AddSubmonoid ℕ) (a : ℕ) (Ts : List ℕ)
    {r : ZMod a} (hr : r ∈ aperySum S a Ts) :
    ∃ x : ℕ, x ∈ S ∧ x ≤ Ts.sum ∧ (x : ZMod a) = r := by
  classical
  induction Ts generalizing r with
  | nil =>
      have hr0 : r = 0 := Finset.mem_singleton.mp hr
      exact ⟨0, S.zero_mem, by simp, by simp [hr0]⟩
  | cons T Ts ih =>
      change r ∈ aperyPrefix S a T + aperySum S a Ts at hr
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp hr
      obtain ⟨x, hx0, hxp⟩ := Finset.mem_image.mp hp
      have hxT := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx0).1).2
      have hxS := (Finset.mem_filter.mp hx0).2
      obtain ⟨y, hyS, hyT, hyq⟩ := ih hq
      refine ⟨x + y, S.add_mem hxS hyS, ?_, ?_⟩
      · exact Nat.add_le_add hxT hyT
      · rw [Nat.cast_add, hxp, hyq, hpq]

/-- Exact soundness of an Apéry row's **noncoverage** hypothesis: for any modulus
`a∈S`, the selected residue sumset cannot contain the target under the strict
physical budget. This does not itself use any sumset cardinality theorem. -/
theorem aperySum_avoids_target (S : AddSubmonoid ℕ) (a n : ℕ) (Ts : List ℕ)
    (ha : a ∈ S) (hn : n ∉ S) (hbudget : Ts.sum < n + a) :
    (n : ZMod a) ∉ aperySum S a Ts := by
  intro hh
  obtain ⟨x, hx, hxt, hmod⟩ := aperySum_mem_has_witness S a Ts hh
  have hmod' : x ≡ n [MOD a] := by
    simpa only [Nat.ModEq, ZMod.val_natCast] using congrArg ZMod.val hmod
  exact hn (target_mem_of_modEq S ha hx (le_target_of_modEq_and_lt (hxt.trans_lt hbudget) hmod') hmod')

end JSP000299
