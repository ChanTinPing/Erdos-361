import JSP000299.ThirdCrossingSpanQuotient
import JSP000299.ThirdCrossingFiniteGeometry

open scoped Pointwise Classical
namespace JSP000299.ThirdCrossing

/-- In a real integer interval, each cyclic class has at most one point
per consecutive block of length equal to the additive order. -/
theorem card_le_cyclic_classes_mul_blocks
    {G : Type*} [AddCommGroup G] (g : G) (m : ℕ) (hm : 0<m) (hg : addOrderOf g=m)
    (I : Finset ℕ) (V : Finset G) {a b : ℕ}
    (hI : I⊆Finset.Icc a b) (hV : ∀ x∈I, x•g∈V) :
    I.card≤V.card*((b-a)/m+1) := by
  let f (x : ℕ) : G×ℕ := (x•g,(x-a)/m)
  have inj : Set.InjOn f I := by
    intro u hu v hv he
    have hua := (Finset.mem_Icc.mp (hI (Finset.mem_coe.mp hu))).1
    have hva := (Finset.mem_Icc.mp (hI (Finset.mem_coe.mp hv))).1
    have hp : u•g=v•g := congrArg Prod.fst he
    have hq : (u-a)/m=(v-a)/m := congrArg Prod.snd he
    have hU := Nat.mod_add_div (u-a) m
    have hW := Nat.mod_add_div (v-a) m
    have hUm := Nat.mod_lt (u-a) hm
    have hWm := Nat.mod_lt (v-a) hm
    rw [←hq] at hW
    have between (x y : ℕ) (hxy : x≤y) (heq : x•g=y•g) (hsmall : y-x<m) : x=y := by
      have he' : x•g+(y-x)•g=x•g+0 := by rw [←add_nsmul,Nat.add_sub_of_le hxy,←heq,add_zero]
      have h0 : (y-x)•g=0 := add_left_cancel he'
      have H := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      rw [hg] at H
      have HH := Nat.eq_zero_of_dvd_of_lt H hsmall
      omega
    rcases le_total u v with h|h
    · exact between u v h hp (by omega)
    · exact (between v u h hp.symm (by omega)).symm
  have H : I.image f⊆V.product (Finset.range ((b-a)/m+1)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,hxB⟩ := Finset.mem_Icc.mp (hI hx)
    exact Finset.mem_product.mpr ⟨hV x hx,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hxB a)))⟩
  have h := Finset.card_le_card H
  rw [Finset.card_image_of_injOn inj] at h
  change I.card ≤ (V ×ˢ Finset.range ((b-a)/m+1)).card at h
  rwa [Finset.card_product,Finset.card_range] at h

theorem spanProjection_natCast {d : ℕ} (P : Finset (ZMod d)) (x : ℕ) :
    spanProjection P (x:ZMod d)=x•spanProjection P 1 := by
  calc
    _=spanProjection P (x•(1:ZMod d)) := by simp
    _=_ := by rw [map_nsmul]

/-- Exact finite whole-window, middle-window and exterior quotient capacities.
No type enumeration is needed; only the number of occupied classes and
aperiodic two-fold Kneser growth remain. -/
theorem finite_quotient_capacities
    (Q : Finset ℕ) {d s t : ℕ} [NeZero d] (hd : 0<d) (hst : s≤t) (htd : t<d)
    (hQ : Q⊆Finset.Icc 0 d) (h0 : 0∈Q) {r : ℕ}
    (hmiss : (r:ZMod d)∉spanResidues Q d+spanResidues Q d)
    (hleft : ∀ x∈Q, 0<x → x<s →
      ((s-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d)
    (hright : ∀ x∈Q, t<x → x<d →
      ((d+t-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d) :
    let P := spanResidues Q d
    let m := Nat.card (SpanQuotient P)
    let v := (projectedSpan P).card
    0<m ∧ 2*v≤m ∧
    Q.card≤v*(d/m+1) ∧
    (Q.filter (fun x => s≤x ∧ x≤t)).card≤v*((t-s)/m+1) ∧
    Q.card≤(m+1-2*v)*(d/m+1)+(Q.filter (fun x => s≤x ∧ x≤t)).card+2 := by
  classical
  let P := spanResidues Q d
  let G := SpanQuotient P
  let f := spanProjection P
  let g := f 1
  let m := Nat.card G
  letI : Fintype G := Fintype.ofFinite G
  let U := projectedSpan P
  let V := U+U
  let u := U.card
  let C := (Finset.univ : Finset G)\V
  have hm : 0<m := Nat.card_pos
  have hg : addOrderOf g=m := spanQuotient_order P
  have hP0 : 0∈P := Finset.mem_image.mpr ⟨0,h0,by simp⟩
  have hmiss' : f (r:ZMod d)∉V := fun H => hmiss ((spanProjection_saturated P hP0 _).mp H)
  have hU2 : 2*u≤m := by
    let L := U.image (fun z : G => f (r:ZMod d)-z)
    have hL : L.card=u := by
      apply Finset.card_image_of_injective
      intro x y h
      exact sub_right_injective h
    have hD : Disjoint L U := by
      apply Finset.disjoint_left.mpr
      intro x hx hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      apply hmiss'
      exact Finset.mem_add.mpr ⟨f (r:ZMod d)-y,hu,y,hy,sub_add_cancel _ _⟩
    have HH := Finset.card_le_univ (L∪U)
    rw [Finset.card_union_of_disjoint hD,hL,←Nat.card_eq_fintype_card] at HH
    change u+u≤m at HH
    omega
  have hVlow := projectedSpan_card_twice_le P hP0
  change 2*u≤V.card+1 at hVlow
  have hCcard : C.card≤m+1-2*u := by
    have hS : V⊆(Finset.univ:Finset G) := Finset.subset_univ _
    change ((Finset.univ:Finset G)\V).card≤m+1-2*u
    rw [Finset.card_sdiff_of_subset hS,Finset.card_univ,←Nat.card_eq_fintype_card]
    change m-V.card≤m+1-2*u
    omega
  have hmem (x : ℕ) (hx : x∈Q) : x•g∈U := by
    have h : (x:ZMod d)∈P := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    change x•f 1∈P.image f
    rw [←spanProjection_natCast P x]
    exact Finset.mem_image.mpr ⟨(x:ZMod d),h,rfl⟩
  let M := Q.filter (fun x => s≤x ∧ x≤t)
  have hMsub : M⊆Finset.Icc s t := by
    intro x hx
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2
  have hMc := card_le_cyclic_classes_mul_blocks g m hm hg M U hMsub
    (fun x hx => hmem x (Finset.mem_filter.mp hx).1)
  have hQ' := card_le_cyclic_classes_mul_blocks g m hm hg Q U hQ hmem
  let L := Q.filter (fun x => 0<x ∧ x<s)
  let H := Q.filter (fun x => t<x ∧ x<d)
  let low := L.image (fun x => s-x)
  let high := H.image (fun x => d+t-x)
  have hlow : low.card=L.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    obtain ⟨_,_,hxs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_,_,hys⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    change s-x=s-y at he
    omega
  have hhigh : high.card=H.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    obtain ⟨_,_,hxd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_,_,hyd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    change d+t-x=d+t-y at he
    omega
  have hdis : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro z hl hh
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
    obtain ⟨_,hx0,hxs⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hyt,hyd⟩ := Finset.mem_filter.mp hy
    omega
  have hEM {x : ℕ} (he : x∈low∪high) :
      x≤d ∧ x•g∈C := by
    have h : x≤d ∧ (x:ZMod d)∉P+P := by
      rcases Finset.mem_union.mp he with HH | HH
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp HH
        obtain ⟨hyQ,hy0,hys⟩ := Finset.mem_filter.mp hy
        exact ⟨by omega,hleft y hyQ hy0 hys⟩
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp HH
        obtain ⟨hyQ,hys,hyd⟩ := Finset.mem_filter.mp hy
        exact ⟨by omega,hright y hyQ hys hyd⟩
    refine ⟨h.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [show x•g=f (x:ZMod d) from (spanProjection_natCast P x).symm]
    exact fun z => h.2 ((spanProjection_saturated P hP0 _).mp z)
  have hEC := card_le_cyclic_classes_mul_blocks g m hm hg (low∪high) C
    (fun x hx => Finset.mem_Icc.mpr ⟨Nat.zero_le x,(hEM hx).1⟩) (fun _ hx => (hEM hx).2)
  rw [Finset.card_union_of_disjoint hdis,hlow,hhigh,Nat.sub_zero] at hEC
  have hSub : Q⊆L∪(H∪(M∪{0,d})) := by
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
  have hExt : Q.card≤L.card+H.card+M.card+2 := by
    have H0 := Finset.card_le_card hSub
    have H1 := Finset.card_union_le L (H∪(M∪({0,d}:Finset ℕ)))
    have H2 := Finset.card_union_le H (M∪({0,d}:Finset ℕ))
    have H3 := Finset.card_union_le M ({0,d}:Finset ℕ)
    have H4 : ({0,d}:Finset ℕ).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hCost := hEC.trans (Nat.mul_le_mul_right _ hCcard)
  refine ⟨hm,hU2,by simpa only [Nat.sub_zero] using hQ',hMc,?_⟩
  change Q.card≤(m+1-2*u)*(d/m+1)+M.card+2
  omega

end JSP000299.ThirdCrossing
