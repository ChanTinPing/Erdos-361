import JSP000299.ThirdCrossingExteriorCount
import JSP000299.LevSelectedWindowLimit

open scoped Pointwise Classical
namespace JSP000299.ThirdCrossing

/-- For an actual rank-two section, only its true selected points and
anchors are used to obtain the two cyclic omissions and the real-width
exterior loss. The rank hypothesis is upstream and not needed here. -/
theorem oneLayer_finite_arc_geometry
    (S : AddSubmonoid ℕ) (Q : Finset ℕ) {n a d r : ℕ}
    (hn : n∉S) (ha : a∈S) (hb : a+d∈S)
    (hQ : Q⊆Finset.Icc 0 d) (hQsel : ∀ x∈Q, a+x∈S) (h0 : 0∈Q)
    (hn5 : n=5*a+r) (hd : 0<d) (hdl : d<r) (hdr : r<2*d)
    (h2 : 2*d<r+a) (h3 : r+a<3*d) (hst : r-d≤r+a-2*d) :
    let W := spanResidues Q d+spanResidues Q d
    let s := r-d
    let t := r+a-2*d
    ((r:ZMod d)∉W) ∧ ((r+a:ℕ):ZMod d)∉W ∧
    (∀ x∈Q, 0<x → x<s → ((s-x:ℕ):ZMod d)∉W) ∧
    (∀ x∈Q, t<x → x<d → ((d+t-x:ℕ):ZMod d)∉W) ∧
    3*Q.card≤d+(Q.filter (fun x => s≤x ∧ x≤t)).card+W.addStab.card+4 := by
  let W := spanResidues Q d+spanResidues Q d
  let s := r-d
  let t := r+a-2*d
  have htD : t<d := by dsimp only [t]; omega
  have hfirst : (r:ZMod d)∉W := by
    intro hr
    exact hn (two_projected_adds_force_mem S Q (z:=0) (k:=5) hd (by decide)
      hQ hQsel ha hb S.zero_mem (by omega) hdl (by omega) hr)
  have hsecond : ((r+a:ℕ):ZMod d)∉W := by
    intro hr
    exact hn (two_projected_adds_force_mem S Q (z:=0) (k:=4) hd (by decide)
      hQ hQsel ha hb S.zero_mem (by omega) (by omega) (by omega) hr)
  have hlo : ∀ x∈Q, 0<x → x<s → ((s-x:ℕ):ZMod d)∉W := by
    intro x hx hx0 hxs hh
    let y := r-x
    have hy : y=(s-x)+d := by dsimp only [y,s] at *; omega
    have HH : (y:ZMod d)∈W := by
      rw [hy,Nat.cast_add,ZMod.natCast_self,add_zero]
      exact hh
    exact hn (two_projected_adds_force_mem S Q (z:=a+x) (k:=4) hd (by decide)
      hQ hQsel ha hb (hQsel x hx) (by dsimp only [y,s] at *; omega)
      (by dsimp only [y,s] at *; omega) (by dsimp only [y,s] at *; omega) HH)
  have hhi : ∀ x∈Q, t<x → x<d → ((d+t-x:ℕ):ZMod d)∉W := by
    intro x hx hxt hxd hh
    let y := r+a-x
    have hy : y=(d+t-x)+d := by dsimp only [y,t] at *; omega
    have HH : (y:ZMod d)∈W := by
      rw [hy,Nat.cast_add,ZMod.natCast_self,add_zero]
      exact hh
    exact hn (two_projected_adds_force_mem S Q (z:=a+x) (k:=3) hd (by decide)
      hQ hQsel ha hb (hQsel x hx) (by dsimp only [y,t] at *; omega)
      (by dsimp only [y,t] at *; omega) (by dsimp only [y,t] at *; omega) HH)
  exact ⟨hfirst,hsecond,hlo,hhi,exterior_three_count_bound Q hd hst htD hQ h0 hlo hhi⟩

/-- The shifted source reaches both endpoints, and shifting has not
changed its cardinality. -/
theorem canonical_shifted_section
    {S : AddSubmonoid ℕ} {P : Finset ℕ} {a b g κ : ℕ}
    (h : LevProfileSection S P a b g κ) :
    let Q := P.image (fun x : ℕ => x-a)
    Q.card=P.card ∧ Q⊆Finset.Icc 0 (b-a) ∧ 0∈Q ∧
      a∈S ∧ a+(b-a)∈S ∧ ∀ x∈Q, a+x∈S := by
  classical
  let Q := P.image (fun x : ℕ => x-a)
  have hcard : Q.card=P.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have hx' := (Finset.mem_Icc.mp (h.bounds (Finset.mem_coe.mp hx))).1
    have hy' := (Finset.mem_Icc.mp (h.bounds (Finset.mem_coe.mp hy))).1
    change x-a=y-a at hh
    omega
  have hsub : Q⊆Finset.Icc 0 (b-a) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,Nat.sub_le_sub_right (Finset.mem_Icc.mp (h.bounds hy)).2 a⟩
  have h0 : 0∈Q := Finset.mem_image.mpr ⟨a,h.min_mem,Nat.sub_self _⟩
  have hb : a+(b-a)∈S := by
    rw [Nat.add_sub_of_le h.increasing.le]
    exact h.included _ h.max_mem
  refine ⟨hcard,hsub,h0,h.included _ h.min_mem,hb,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.add_sub_of_le (Finset.mem_Icc.mp (h.bounds hy)).1]
  exact h.included _ hy

end JSP000299.ThirdCrossing
