import JSP000299.ThirdCrossingProjectionCaps
import JSP000299.CompletePhysicalIntervals
import JSP000299.ThirdCrossingRows

open Filter Topology
open scoped Pointwise Classical
namespace JSP000299.ThirdCrossing

/-- Natural subtraction agrees eventually with real subtraction when the
normalized limiting difference is positive. -/
theorem tendsto_nat_sub_of_strict
    {r : ℕ→ℝ} {u v : ℕ→ℕ} {U V : ℝ} (hr : Tendsto r atTop atTop)
    (hu : Tendsto (fun i => (u i:ℝ)/r i) atTop (𝓝 U))
    (hv : Tendsto (fun i => (v i:ℝ)/r i) atTop (𝓝 V))
    (h : V<U) :
    Tendsto (fun i => ((u i-v i:ℕ):ℝ)/r i) atTop (𝓝 (U-V)) ∧
    ∀ᶠ i in atTop, v i≤u i := by
  have hNat : ∀ᶠ i in atTop, v i≤u i := by
    filter_upwards [hv.eventually_lt hu h,hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi hs
    exact_mod_cast ((div_lt_div_iff_of_pos_right hs).mp hi).le
  refine ⟨(hu.sub hv).congr' ?_,hNat⟩
  filter_upwards [hNat] with i hi
  rw [Nat.cast_sub hi,sub_div]

/-- Uniformly compare integer quotient blocks with an affine real
capacity plus one unit of endpoint cost per occupied class. -/
theorem normalized_block_budget (k v d m : ℕ) (R : ℝ) (hR : 0<R) (hm : 0<m)
    (h : k≤v*(d/m+1)) : (k:ℝ)/R≤(v:ℝ)*((d:ℝ)/R/(m:ℝ)+1/R) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have h0 : ((d/m:ℕ):ℝ)≤(d:ℝ)/(m:ℝ) := (le_div_iff₀ hm').2
    (by exact_mod_cast Nat.div_mul_le_self d m)
  have h1 : (k:ℝ)≤(v:ℝ)*(((d/m:ℕ):ℝ)+1) := by exact_mod_cast h
  have H := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h0 (le_refl _)) (Nat.cast_nonneg _))
  apply (div_le_iff₀ hR).2
  convert H using 1
  field_simp <;> ring

/-- The shifted middle source really contains exactly the true selected
prefix difference, rather than an arbitrary subcollection of selected points. -/
theorem shifted_middle_card_eq
    {S : AddSubmonoid ℕ} {P : Finset ℕ} {a b s t : ℕ}
    (hP : P⊆Finset.Icc a b) (hmem : ∀ x∈P, x∈S) (hfull : ∀ x∈S, a≤x→x≤b→x∈P)
    (hab : a≤b) (hst : s≤t) (ht : t≤b-a) :
    ((P.image (fun x : ℕ => x-a)).filter (fun x => s≤x∧x≤t)).card=
      ((Finset.Icc (a+s) (a+t)).filter (·∈S)).card := by
  let M := (Finset.Icc (a+s) (a+t)).filter (·∈S)
  have hEq : ((P.image (fun x : ℕ => x-a)).filter (fun x => s≤x∧x≤t)) =
      M.image (fun x => x-a) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hx,hlim⟩ := Finset.mem_filter.mp hz
      obtain ⟨x,hxP,rfl⟩ := Finset.mem_image.mp hx
      have hxa := (Finset.mem_Icc.mp (hP hxP)).1
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega,by omega⟩,hmem x hxP⟩,rfl⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      have hPb : x∈P := hfull x hs (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hPb,rfl⟩,by omega,by omega⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).1
  have hr := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
  change x-a=y-a at h
  omega

/-- In a finite quotient where the target is divisible by the quotient
order, the two arc omissions rule out orders 1 and 2, and order 5. -/
theorem span_order_ne_of_omissions {d : ℕ} [NeZero d]
    (P : Finset (ZMod d)) (h0 : 0∈P) {n a r : ℕ}
    (hn : n=5*a+r) (hdiv : Nat.card (SpanQuotient P)∣n)
    (h₁ : (r:ZMod d)∉P+P) (h₂ : ((r+a:ℕ):ZMod d)∉P+P) :
    3≤Nat.card (SpanQuotient P) ∧ Nat.card (SpanQuotient P)≠5 := by
  let m := Nat.card (SpanQuotient P)
  let f := spanProjection P
  let g := f 1
  have hg : addOrderOf g=m := spanQuotient_order P
  have hkill {x : ℕ} (hx : m∣x) : f (x:ZMod d)=0 := by
    rw [spanProjection_natCast]
    apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
    rwa [hg]
  have hN0 := hkill hdiv
  have hU0 : 0∈projectedSpan P := Finset.mem_image.mpr ⟨0,h0,map_zero f⟩
  have hV0 : 0∈projectedSpan P+projectedSpan P :=
    Finset.mem_add.mpr ⟨0,hU0,0,hU0,by simp⟩
  have hforbid₁ : ¬m∣5 := by
    intro h
    have ha0 : f ((5*a:ℕ):ZMod d)=0 := hkill (h.trans (dvd_mul_right _ _))
    have hEq : f (r:ZMod d)=0 := by
      have H : f (n:ZMod d)=f ((5*a:ℕ):ZMod d)+f (r:ZMod d) := by rw [hn,Nat.cast_add,map_add]
      rw [hN0,ha0,zero_add] at H
      exact H.symm
    apply h₁ ((spanProjection_saturated P h0 _).mp _)
    rw [show spanProjection P (r:ZMod d)=0 from hEq]
    exact hV0
  have hforbid₂ : ¬m∣4 := by
    intro h
    have ha0 : f ((4*a:ℕ):ZMod d)=0 := hkill (h.trans (dvd_mul_right _ _))
    have hr : n=4*a+(r+a) := by omega
    have hEq : f ((r+a:ℕ):ZMod d)=0 := by
      have H : f (n:ZMod d)=f ((4*a:ℕ):ZMod d)+f ((r+a:ℕ):ZMod d) := by rw [hr,Nat.cast_add,map_add]
      rw [hN0,ha0,zero_add] at H
      exact H.symm
    apply h₂ ((spanProjection_saturated P h0 _).mp _)
    rw [show spanProjection P ((r+a:ℕ):ZMod d)=0 from hEq]
    exact hV0
  have hmpos : 0<m := Nat.card_pos
  change 3≤m ∧ m≠5
  refine ⟨?_,fun he => hforbid₁ (he ▸ dvd_refl m)⟩
  by_contra! h
  have h' : m=1∨m=2 := by omega
  rcases h' with h'|h' <;> exact hforbid₂ (h'.symm ▸ (by decide : _))

end JSP000299.ThirdCrossing
