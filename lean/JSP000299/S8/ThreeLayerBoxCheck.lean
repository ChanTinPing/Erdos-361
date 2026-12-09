import JSP000299.S8.ThreeLayerBoxRules

namespace JSP000299.S8
open Certificates
namespace ThreeLayerBoxes

private def trim (D : ℕ) : RawTerms → SparseTerms D
  | [] => []
  | (i,c)::xs => if h : i<D then (⟨i,h⟩,c)::trim D xs else trim D xs
private theorem trim_value {D : ℕ} {x : ℕ→ℝ} (hz : ∀ i≥D, x i=0) (s : RawTerms) :
    (trim D s).value (fun i => x i.val) = rawValue x s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨i,c⟩
    by_cases hi : i<D
    · simp [trim,hi,SparseTerms.value,rawValue,ih]
    · simp [trim,hi,rawValue,ih,hz i (le_of_not_gt hi)]

def dual (r : Rect) (D : ℕ) (xs : List (Row×ℚ)) : SparseDual xs.length D where
  rows i := trim D ((xs.get i).1.terms r)
  rhs i := (xs.get i).1.rhs r
  weight i := (xs.get i).2
  objective i := if i.val=0 then 1 else 0
  cap := 59/14

def BoxVerified (mid : Bool) (r : Rect) (D : ℕ) (xs : List (Row×ℚ)) : Prop :=
  0<D ∧ r.t D≤r.a0 ∧
  xs.all (fun p => p.1.good r mid && decide (0≤p.2)) = true ∧
  (dual r D xs).fastUpper≤1
instance (mid : Bool) (r : Rect) (D : ℕ) (xs : List (Row×ℚ)) :
    Decidable (BoxVerified mid r D xs) := by unfold BoxVerified; infer_instance

def Side (mid : Bool) (A B : ℝ) : Prop :=
  if mid then A<79/63 ∧ A+8/21<B ∧ B<gapD A-A else 8/5<B
def Covered (mid : Bool) (r : Rect) : Prop :=
  ∀ {F : ℝ→ℝ} {A B : ℝ}, r.contains A B → Side mid A B → Profile mid F A B → F capR≤1

theorem covers_of_verified {mid : Bool} {r : Rect} {D : ℕ} {xs : List (Row×ℚ)}
    (hv : BoxVerified mid r D xs) : Covered mid r := by
  intro F A B hR _ hp
  obtain ⟨hd,hz,hrows,hc⟩ := hv
  let x : ℕ→ℝ := fun i => F (r.t i:ℝ)
  have hzero (i : ℕ) (hi : D ≤ i) : x i=0 := by
    apply hp.vanish
    have hr : (r.t i:ℝ)≤(r.a0:ℝ) := by exact_mod_cast (r.t_mono hi).trans hz
    exact hr.trans hR.1
  have rowOk (i : Fin xs.length) := List.all_eq_true.mp hrows (xs.get i) (List.get_mem xs i)
  have passes (i : Fin xs.length) := by
    have h := rowOk i
    rw [Bool.and_eq_true] at h
    exact h
  have hw (i : Fin xs.length) : 0≤(dual r D xs).weight i :=
    of_decide_eq_true (passes i).2
  have hfeas : (dual r D xs).Feasible (fun i => x i.val) := by
    refine ⟨fun i => hp.nonneg _, ?_, ?_⟩
    · intro i
      change F (r.t i.val:ℝ)≤((59/14:ℚ):ℝ)
      have ht : (r.t i.val:ℝ)≤capR := by
        change (r.t i.val:ℝ)≤(59:ℝ)/14
        simpa using (Rat.cast_le (K:=ℝ)).mpr (show r.t i.val≤59/14 by unfold Rect.t Rect.q; apply sub_le_self; positivity)
      have ha0 : (0:ℝ)≤A := le_trans (show 0≤(r.a0:ℝ) by unfold Rect.a0 Rect.q; positivity) hR.1
      have hFc := hp.lip 0 capR (by norm_num [capR])
      rw [hp.vanish 0 ha0,sub_zero,sub_zero] at hFc
      exact (hp.mono ht).trans (by norm_num [capR] at hFc ⊢; exact hFc)
    · intro i
      change (trim D ((xs.get i).1.terms r)).value (fun i => x i.val)≤_
      rw [trim_value hzero]
      exact (xs.get i).1.sound hp hR (passes i).1
  let z : Fin D := ⟨0,hd⟩
  have hs := SparseDual.soundAt (d:=dual r D xs) (i:=z)
    (fun j => by simp [dual,z,Fin.ext_iff]) (SparseDual.verify_fast _ _ hw hc) hfeas
  simpa [x,z,Rect.t,Rect.q,capR] using hs

end ThreeLayerBoxes
end JSP000299.S8
