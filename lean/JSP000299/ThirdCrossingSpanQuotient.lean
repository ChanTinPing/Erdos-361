import JSP000299.ThirdCrossingResiduePadding
import JSP000299.KneserApery
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open scoped Pointwise Classical
namespace JSP000299.ThirdCrossing

noncomputable def spanStabilizer {d : ℕ} (P : Finset (ZMod d)) : AddSubgroup (ZMod d) :=
  AddAction.stabilizer (ZMod d) ((P+P : Finset (ZMod d)) : Set (ZMod d))

abbrev SpanQuotient {d : ℕ} (P : Finset (ZMod d)) := (ZMod d) ⧸ spanStabilizer P

noncomputable def spanProjection {d : ℕ} (P : Finset (ZMod d)) : ZMod d →+ SpanQuotient P :=
  QuotientAddGroup.mk' (spanStabilizer P)

noncomputable def projectedSpan {d : ℕ} (P : Finset (ZMod d)) : Finset (SpanQuotient P) :=
  P.image (spanProjection P)

theorem spanProjection_saturated {d : ℕ} (P : Finset (ZMod d))
    (h0 : 0∈P) (x : ZMod d) :
    spanProjection P x∈projectedSpan P+projectedSpan P ↔ x∈P+P := by
  let f := spanProjection P
  let W := P+P
  let U := projectedSpan P
  have hW0 : 0∈W := Finset.mem_add.mpr ⟨0,h0,0,h0,by simp⟩
  have himage : U+U=W.image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a∈P.image f from ha)
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b∈P.image f from hb)
      exact Finset.mem_image.mpr ⟨u+v,Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,map_add f u v⟩
    · intro hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ha
      exact Finset.mem_add.mpr ⟨f u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,
        f v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,(map_add f u v).symm⟩
  change f x∈U+U ↔ x∈W
  rw [himage]
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
    have hf : f (x-y)=0 := by rw [map_sub,he,sub_self]
    have hv : x-y∈spanStabilizer P := (QuotientAddGroup.eq_zero_iff _).mp hf
    have hs : x-y∈W.addStab := by
      change x-y∈(W.addStab : Set (ZMod d))
      rw [Finset.coe_addStab (show W.Nonempty from ⟨0,hW0⟩)]
      exact hv
    have hh := (Finset.mem_addStab' (show W.Nonempty from ⟨0,hW0⟩)).mp hs hy
    change x-y+y∈W at hh
    simpa only [sub_add_cancel] using hh
  · intro hx
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

theorem projectedSpan_card_twice_le {d : ℕ} (P : Finset (ZMod d)) (h0 : 0∈P) :
    2*(projectedSpan P).card≤(projectedSpan P+projectedSpan P).card+1 := by
  let f := spanProjection P
  let W := P+P
  let U := projectedSpan P
  let V := U+U
  have hW0 : 0∈W := Finset.mem_add.mpr ⟨0,h0,0,h0,by simp⟩
  have hU0 : 0∈U := Finset.mem_image.mpr ⟨0,h0,map_zero f⟩
  have hV0 : 0∈V := Finset.mem_add.mpr ⟨0,hU0,0,hU0,by simp⟩
  have hVne : V.Nonempty := ⟨0,hV0⟩
  have hWne : W.Nonempty := ⟨0,hW0⟩
  have hs : V.addStab={0} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (spanStabilizer P) z
      change f x=z at hx
      have hfix : x∈W.addStab := by
        apply (Finset.mem_addStab' hWne).mpr
        intro y hy
        apply (spanProjection_saturated P h0 _).mp
        change f (x+y)∈V
        rw [map_add,hx]
        exact (Finset.mem_addStab' hVne).mp hz ((spanProjection_saturated P h0 _).mpr hy)
      have xH : x∈spanStabilizer P := by
        change x∈(↑W.addStab : Set (ZMod d)) at hfix
        rw [Finset.coe_addStab hWne] at hfix
        exact hfix
      rw [Finset.mem_singleton,←hx]
      exact (QuotientAddGroup.eq_zero_iff _).mpr xH
    · intro hz
      rw [Finset.mem_singleton.mp hz]
      exact hVne.zero_mem_addStab
  have H := Finset.add_kneser (s:=U) (t:=U)
  change (U+V.addStab).card+(U+V.addStab).card≤V.card+V.addStab.card at H
  rw [hs] at H
  simpa [Finset.singleton_zero,two_mul] using H

theorem spanQuotient_order {d : ℕ} [NeZero d] (P : Finset (ZMod d)) :
    addOrderOf (spanProjection P 1)=Nat.card (SpanQuotient P) := by
  let f := spanProjection P
  have htop : AddSubgroup.zmultiples (f 1)=⊤ := by
    apply top_unique
    intro q hq
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (spanStabilizer P) q
    change f x=q at hx
    rw [←hx,←ZMod.natCast_zmod_val x,show (x.val:ZMod d)=x.val • (1:ZMod d) by simp,map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  have H := Nat.card_zmultiples (a:=f 1)
  rw [htop,Nat.card_congr AddSubgroup.topEquiv.toEquiv] at H
  exact H.symm

theorem spanQuotient_card_mul_stab {d : ℕ} [NeZero d] (P : Finset (ZMod d)) (h0 : 0∈P) :
    Nat.card (SpanQuotient P)*(P+P : Finset (ZMod d)).addStab.card=d := by
  let W := P+P
  let H := spanStabilizer P
  have hW0 : 0∈W := Finset.mem_add.mpr ⟨0,h0,0,h0,by simp⟩
  have hW : W.Nonempty := ⟨0,hW0⟩
  have htype : ↥H=↥W.addStab := by
    change ↥(AddAction.stabilizer (ZMod d) (W : Set (ZMod d)))=↥W.addStab
    rw [←SetLike.coe_sort_coe,←Finset.coe_addStab hW,Finset.coe_sort_coe]
  have hcard : Nat.card H=W.addStab.card := by
    rw [htype,Nat.card_eq_fintype_card,Fintype.card_coe]
  change Nat.card ((ZMod d) ⧸ H)*W.addStab.card=d
  rw [←hcard,←AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H,
    Nat.card_eq_fintype_card,ZMod.card]

end JSP000299.ThirdCrossing
