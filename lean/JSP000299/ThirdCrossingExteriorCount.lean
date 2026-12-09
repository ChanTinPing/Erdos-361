import JSP000299.ThirdCrossingResiduePadding
import JSP000299.KneserCount

open scoped Pointwise
namespace JSP000299.ThirdCrossing

/-- Quotienting an actual integer section by its span loses at most the
single collision between the two outer endpoints. -/
theorem spanResidues_card_add_one_ge
    (Q : Finset ℕ) {d : ℕ} (hd : 0<d) (hQ : Q⊆Finset.Icc 0 d) :
    Q.card≤(spanResidues Q d).card+1 := by
  classical
  let f (x : ℕ) : ZMod d := (x:ZMod d)
  let P := Q.erase d
  have hf : Set.InjOn f P := by
    intro u hu v hv he
    obtain ⟨hu',huQ⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hu)
    obtain ⟨hv',hvQ⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hv)
    have hU := (Finset.mem_Icc.mp (hQ huQ)).2
    have hV := (Finset.mem_Icc.mp (hQ hvQ)).2
    have hmod := (ZMod.natCast_eq_natCast_iff' u v d).1 he
    rw [Nat.mod_eq_of_lt (by omega : u<d),Nat.mod_eq_of_lt (by omega : v<d)] at hmod
    exact hmod
  have hsub : P.image f⊆spanResidues Q d := by
    unfold spanResidues
    exact Finset.image_subset_image (Finset.erase_subset d Q)
  have HH := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hf] at HH
  have H : Q.card≤P.card+1 := by
    by_cases hc : d∈Q
    · have HE := Finset.card_erase_add_one hc
      change P.card+1=Q.card at HE
      exact HE.ge
    · rw [show P=Q from Finset.erase_eq_of_notMem hc]
      omega
  omega

/-- Actual integer exterior omission plus Kneser. The four units of
slack are only from the three endpoint collisions: two omitted integer
edges and the possible single quotient collision counted twice. -/
theorem exterior_three_count_bound
    (Q : Finset ℕ) {d s t : ℕ} (hd : 0<d) (hst : s≤t) (htd : t<d)
    (hQ : Q⊆Finset.Icc 0 d) (h0 : 0∈Q)
    (hleft : ∀ x∈Q, 0<x → x<s →
      ((s-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d)
    (hright : ∀ x∈Q, t<x → x<d →
      ((d+t-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d) :
    3*Q.card≤d+(Q.filter (fun x => s≤x ∧ x≤t)).card+
      ((spanResidues Q d+spanResidues Q d).addStab).card+4 := by
  classical
  let P := spanResidues Q d
  let W := P+P
  let L := Q.filter (fun x => 0<x ∧ x<s)
  let H := Q.filter (fun x => t<x ∧ x<d)
  let M := Q.filter (fun x => s≤x ∧ x≤t)
  have hExt : L.card+H.card+W.card≤d :=
    exterior_count_le_omitted_residues Q hd hst htd hleft hright
  have hsub : Q⊆L∪(H∪(M∪{0,d})) := by
    intro x hx
    have hxd := (Finset.mem_Icc.mp (hQ hx)).2
    by_cases h0x : x=0
    · simp [h0x]
    by_cases hdx : x=d
    · simp [hdx]
    by_cases hxS : x<s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,by omega,hxS⟩))
    by_cases hxT : t<x
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hx,hxT,by omega⟩))))
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inl (Finset.mem_filter.mpr ⟨hx,by omega,by omega⟩))))))
  have hSize : Q.card≤L.card+H.card+M.card+2 := by
    have H0 := Finset.card_le_card hsub
    have H1 := Finset.card_union_le L (H∪(M∪({0,d}:Finset ℕ)))
    have H2 := Finset.card_union_le H (M∪({0,d}:Finset ℕ))
    have H3 := Finset.card_union_le M ({0,d}:Finset ℕ)
    have H4 : ({0,d}:Finset ℕ).card≤2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hP0 : 0∈P := by
    unfold P spanResidues
    exact Finset.mem_image.mpr ⟨0,h0,by simp⟩
  have hW0 : 0∈W := Finset.mem_add.mpr ⟨0,hP0,0,hP0,by simp⟩
  have hK0 := (show W.Nonempty from ⟨0,hW0⟩).zero_mem_addStab
  have hPK : P⊆P+W.addStab := by
    intro z hz
    exact Finset.mem_add.mpr ⟨z,hz,0,hK0,by simp⟩
  have HH := Finset.add_kneser (s:=P) (t:=P)
  change (P+W.addStab).card+(P+W.addStab).card≤W.card+W.addStab.card at HH
  have H1 := Finset.card_le_card hPK
  have H2 : Q.card≤P.card+1 := spanResidues_card_add_one_ge Q hd hQ
  change 3*Q.card≤d+M.card+W.addStab.card+4
  omega

end JSP000299.ThirdCrossing
