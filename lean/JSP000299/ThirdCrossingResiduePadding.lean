import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

open scoped Pointwise

namespace JSP000299.ThirdCrossing

noncomputable def spanResidues (Q : Finset ℕ) (d : ℕ) : Finset (ZMod d) := by
  classical
  exact Q.image (fun x : ℕ => (x:ZMod d))

/-- A two-fold projected witness can be padded by actual span anchors.
The open interval on t is essential: it both prevents wrap from above t
and leaves at most k-2 span anchors to append to two selected elements. -/
theorem two_projected_adds_force_mem
    (S : AddSubmonoid ℕ) (Q : Finset ℕ) {d a n z t k : ℕ}
    (hd : 0<d) (hk : 2≤k) (hQ : Q⊆Finset.Icc 0 d)
    (hQsel : ∀ x∈Q, a+x∈S) (ha : a∈S) (hb : a+d∈S) (hz : z∈S)
    (hN : n=z+k*a+t) (hlo : d<t) (hhi : t<(k-1)*d)
    (hres : (t:ZMod d)∈spanResidues Q d+spanResidues Q d) : n∈S := by
  classical
  obtain ⟨x,hx,y,hy,he⟩ := Finset.mem_add.mp hres
  obtain ⟨u,hu,huEq⟩ := Finset.mem_image.mp (show x∈Q.image (fun q : ℕ => (q:ZMod d)) by simpa only [spanResidues] using hx)
  obtain ⟨v,hv,hvEq⟩ := Finset.mem_image.mp (show y∈Q.image (fun q : ℕ => (q:ZMod d)) by simpa only [spanResidues] using hy)
  rw [←huEq,←hvEq,←Nat.cast_add] at he
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have huD := (Finset.mem_Icc.mp (hQ hu)).2
  have hvD := (Finset.mem_Icc.mp (hQ hv)).2
  have hle : u+v≤t := by
    by_contra! hc
    have hD := (Nat.modEq_iff_dvd' hc.le).mp hmod.symm
    obtain ⟨m,hm⟩ := hD
    have hm0 : 0<m := by
      by_contra! h0
      have hm0' : m=0 := by omega
      simp [hm0'] at hm
      omega
    have hD' := Nat.le_mul_of_pos_right d hm0
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  have hjle : j≤k-2 := by
    by_contra! H
    have H' : k-1≤j := by omega
    have HM := Nat.mul_le_mul_left d H'
    rw [Nat.mul_comm d (k-1)] at HM
    omega
  have hparts :=
    S.add_mem (S.add_mem (S.add_mem (S.add_mem hz (hQsel u hu)) (hQsel v hv))
      (S.nsmul_mem hb j)) (S.nsmul_mem ha (k-2-j))
  simp only [Nat.nsmul_eq_mul] at hparts
  have hsum : z+(a+u)+(a+v)+j*(a+d)+(k-2-j)*a=n := by
    have H : k=2+j+(k-2-j) := by omega
    have H' := congrArg (fun x : ℕ => x*a) H
    rw [Nat.add_mul,Nat.add_mul] at H'
    rw [Nat.mul_add,Nat.mul_comm j d]
    omega
  exact hsum ▸ hparts

/-- Bounding the number of residues in the translated exterior: the two
images are separately injective and come from disjoint interior arcs
of the same cyclic modulus. Endpoints are excluded before using this
statement. -/
theorem exterior_count_le_omitted_residues
    (Q : Finset ℕ) {d s t : ℕ} (hd : 0<d) (hst : s≤t) (htd : t<d)
    (hleft : ∀ x∈Q, 0<x → x<s →
      ((s-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d)
    (hright : ∀ x∈Q, t<x → x<d →
      ((d+t-x:ℕ):ZMod d)∉spanResidues Q d+spanResidues Q d) :
    (Q.filter (fun x => 0<x ∧ x<s)).card+(Q.filter (fun x => t<x ∧ x<d)).card+
      (spanResidues Q d+spanResidues Q d).card≤d := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let L := Q.filter (fun x => 0<x ∧ x<s)
  let H := Q.filter (fun x => t<x ∧ x<d)
  let f (x : ℕ) : ZMod d := ((s-x:ℕ):ZMod d)
  let g (x : ℕ) : ZMod d := ((d+t-x:ℕ):ZMod d)
  let W := spanResidues Q d+spanResidues Q d
  have hf : Set.InjOn f L := by
    intro x hx y hy he
    obtain ⟨_,hx0,hxs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_,hy0,hys⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
    rw [Nat.mod_eq_of_lt (by omega : s-x<d),Nat.mod_eq_of_lt (by omega : s-y<d)] at hmod
    omega
  have hg : Set.InjOn g H := by
    intro x hx y hy he
    obtain ⟨_,hxt,hxd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_,hyt,hyd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
    rw [Nat.mod_eq_of_lt (by omega : d+t-x<d),Nat.mod_eq_of_lt (by omega : d+t-y<d)] at hmod
    omega
  have hL : Disjoint (L.image f) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlQ,hl0,hls⟩ := Finset.mem_filter.mp hl
    exact hleft l hlQ hl0 hls hxW
  have hH : Disjoint (H.image g) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hhQ,hht,hhd⟩ := Finset.mem_filter.mp hh
    exact hright h hhQ hht hhd hxW
  have hLH : Disjoint (L.image f) (H.image g) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h,hh,he⟩ := Finset.mem_image.mp hy
    obtain ⟨_,hl0,hls⟩ := Finset.mem_filter.mp hl
    obtain ⟨_,hht,hhd⟩ := Finset.mem_filter.mp hh
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
    rw [Nat.mod_eq_of_lt (by omega : d+t-h<d),Nat.mod_eq_of_lt (by omega : s-l<d)] at hmod
    omega
  have HC := Finset.card_le_univ ((L.image f∪H.image g)∪W)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hL,hH⟩),
    Finset.card_union_of_disjoint hLH,Finset.card_image_of_injOn hf,Finset.card_image_of_injOn hg,
    ZMod.card] at HC
  exact HC

end JSP000299.ThirdCrossing
