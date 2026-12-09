import JSP000299.RepeatedEndpoint

open scoped Pointwise
namespace JSP000299

private def taggedFoldSemigroup (P : Finset ℕ) (q : ℕ) : AddSubmonoid ℕ where
  carrier := {x | ∃ j z : ℕ, z∈addFolds P j ∧ x=j*q+z}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨j,z,hz,rfl⟩ ⟨k,w,hw,rfl⟩
    refine ⟨j+k,z+w,?_,by ring⟩
    rw [addFolds_add]
    exact Finset.mem_add.mpr ⟨z,hz,w,hw,rfl⟩

/-- The same finite endpoint bound when just the prescribed k-fold sum
omits the target. A large additive tag forces the exact number of
summands, so arbitrary-length avoidance is not needed in this form. -/
theorem repeated_exactFold_endpoint_bound (P : Finset ℕ) {u v n k : ℕ}
    (huv : u≤v) (hP : P⊆Finset.Icc u v) (hn : n∉addFolds P k) (hk : 2≤k) :
    (P.card:ℤ)*(k:ℤ) ≤
      max ((n:ℤ)-(k:ℤ)*(u:ℤ)) ((k:ℤ)*(v:ℤ)-(n:ℤ))+(k:ℤ) := by
  let q := n+k*v+1
  let S := taggedFoldSemigroup P q
  let T := P.image (fun x => q+x)
  have hcnt : T.card=P.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hsub : T⊆Finset.Icc (q+u) (q+v) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    have H := Finset.mem_Icc.mp (hP hs)
    exact Finset.mem_Icc.mpr ⟨Nat.add_le_add_left H.1 q,Nat.add_le_add_left H.2 q⟩
  have hS : ∀ x∈T, x∈S := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨1,s,Finset.mem_add.mpr ⟨s,hs,0,by simp,by simp⟩,by simp⟩
  have hforbid : k*q+n∉S := by
    rintro ⟨j,z,hz,he⟩
    have hx : z≤j*v := (Finset.mem_Icc.mp (addFolds_subset_Icc
      (show P⊆Finset.Icc 0 v from fun x hx => Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (Finset.mem_Icc.mp (hP hx)).2⟩) j hz)).2
    have hJ : j=k := by
      rcases lt_trichotomy j k with h|h|h
      · have hkv := Nat.mul_le_mul_right v h.le
        have hq : z<q := by dsimp [q]; omega
        have H₁ : j*q+z<(j+1)*q := by rw [add_mul,one_mul]; omega
        have H₂ : (j+1)*q≤k*q := Nat.mul_le_mul_right _ h
        omega
      · exact h
      · have H₁ : (k+1)*q≤j*q := Nat.mul_le_mul_right _ h
        rw [add_mul,one_mul] at H₁
        have hq : n<q := by dsimp [q]; omega
        omega
    subst j
    have e : n=z := by omega
    exact hn (e.symm ▸ hz)
  have H := repeated_endpoint_bound S T (Nat.add_le_add_left huv q) hsub hS S.zero_mem hforbid hk
  norm_num only [Nat.cast_zero,sub_zero] at H
  rw [hcnt] at H
  have hL : ((k*q+n:ℕ):ℤ)-(k:ℤ)*((q+u:ℕ):ℤ)=(n:ℤ)-(k:ℤ)*(u:ℤ) := by push_cast; ring
  have hR : (k:ℤ)*((q+v:ℕ):ℤ)-((k*q+n:ℕ):ℤ)=(k:ℤ)*(v:ℤ)-(n:ℤ) := by push_cast; ring
  rwa [hL,hR] at H

/-- Divide a genuine selected window in congruence class r by g after
removing r. A particular transformed fold k cannot contain the transformed
target when the source semigroup omits n. The arity is conserved. -/
theorem repeated_actual_affineClass_endpoint
    (S : AddSubmonoid ℕ) (Q : Finset ℕ) {r g u v n k z : ℕ}
    (huv : u≤v) (hQ : Q⊆Finset.Icc u v) (hQmem : ∀ x∈Q, r+g*x∈S)
    (hn : n∉S) (hAffine : n=k*r+g*z) (hk : 2≤k) :
    (Q.card:ℤ)*(k:ℤ) ≤
      max ((z:ℤ)-(k:ℤ)*(u:ℤ)) ((k:ℤ)*(v:ℤ)-(z:ℤ))+(k:ℤ) := by
  apply repeated_exactFold_endpoint_bound Q huv hQ _ hk
  intro hz
  exact hn (hAffine.symm ▸ addFold_affine_mem S Q r g hQmem k hz)

end JSP000299
