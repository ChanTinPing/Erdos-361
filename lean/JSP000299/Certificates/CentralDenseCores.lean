import JSP000299.LevPhysicalBand
import JSP000299.Certificates.CentralDenseMixed

namespace JSP000299.Certificates.CentralDense

def physicalHoles (P : Finset ℕ) (a b : ℕ) : ℕ :=
  (Finset.Icc a b \ P).card

theorem physicalHoles_add_card {P : Finset ℕ} {a b : ℕ}
    (hP : P ⊆ Finset.Icc a b) :
    physicalHoles P a b+P.card=b+1-a := by
  have hpc := Finset.card_le_card hP
  rw [physicalHoles,Finset.card_sdiff_of_subset hP,Nat.sub_add_cancel hpc,Nat.card_Icc]

/-- True rank-one h-fold core, now specialized to the exact integer
number of missing points. No rounding or asymptotic error is hidden in
the endpoint offset: Lev's offset is twice the inclusive hole count. -/
theorem rank_one_true_core (S : AddSubmonoid ℕ) (P : Finset ℕ)
    {a b h z : ℕ} (hP : P⊆Finset.Icc a b) (ha : a∈P) (hb : b∈P)
    (hab : a<b) (hPS : ∀ x∈P, x∈S) (hp : 3≤P.card)
    (hg : JSP000299.levStep P a=1)
    (hκ : ((b-a)/JSP000299.levStep P a-1)/(P.card-2)=1)
    (hh : 2≤h)
    (hL : h*a+2*physicalHoles P a b≤z)
    (hR : z+2*physicalHoles P a b≤h*b) : z∈S := by
  have hκ' : (b-a-1)/(P.card-2)=1 := by
    simpa only [hg,Nat.div_one] using hκ
  have hoff : JSP000299.levLeftOffset P a b=2*(physicalHoles P a b : ℤ) := by
    have he := physicalHoles_add_card hP
    unfold JSP000299.levLeftOffset
    simp only [hg,Nat.div_one,hκ',Nat.cast_one,one_mul]
    omega
  apply JSP000299.lev_physical_band_forces_semigroup_mem S P (h:=h) (w:=0)
    hP ha hb hab hPS hp S.zero_mem (Nat.zero_le _)
  · simp only [hg,Nat.div_one,hκ',mul_one]; exact hh
  · simp only [hg,Nat.cast_one,one_dvd]
  · apply Finset.mem_Icc.mpr
    simp only [hg,hoff,Nat.cast_one,Nat.cast_zero,zero_add,one_mul]
    have hLz : (h:ℤ)*a+2*(physicalHoles P a b : ℤ)≤(z:ℤ) := by exact_mod_cast hL
    have hRz : (z:ℤ)+2*(physicalHoles P a b : ℤ)≤(h:ℤ)*b := by exact_mod_cast hR
    constructor <;> linarith only [hLz,hRz]

/-- Reflection in a missing target turns a covered integer band into
a genuinely empty finite window, including its integral endpoints. -/
theorem reflected_core_forbids (S : AddSubmonoid ℕ) {n l r z : ℕ}
    (hn : n∉S) (hr : r≤n) (hl : l≤r)
    (hcore : ∀ t, l≤t → t≤r → t∈S)
    (hLo : n-r≤z) (hHi : z≤n-l) :
    z∉S := by
  intro hz
  have hS := hcore (n-z) (by omega) (by omega)
  have he : z+(n-z)=n := by omega
  exact hn (he ▸ S.add_mem hz hS)

/-- The span of a finite selected band has small backward gaps when
it contains a long genuine core and a selected anchor on either side.
This accommodates clipping the final band at the cap by taking its
right anchor to be the last point of the truncated core. -/
theorem backwardGap_of_true_core (T : Finset ℕ) {a b p l r q d : ℕ}
    (ha : a∈T) (hp : p∈T) (hq : q∈T)
    (horder : a≤p ∧ p≤l ∧ l≤r ∧ r≤q ∧ q≤b)
    (hcore : ∀ z, l≤z → z≤r → z∈T)
    (hd : p≤a+d ∧ l≤p+d ∧ q≤r+d ∧ b≤q+d) :
    BackwardGap T a b d := by
  intro x hxA hxB
  rcases horder with ⟨haP,hpL,hlR,hrQ,hqB⟩
  rcases hd with ⟨hd1,hd2,hd3,hd4⟩
  by_cases hxP : x<p
  · exact ⟨a,ha,hxA,by omega⟩
  by_cases hxL : x<l
  · exact ⟨p,hp,by omega,by omega⟩
  by_cases hxR : x≤r
  · exact ⟨x,hcore x (by omega) hxR,le_rfl,by omega⟩
  by_cases hxQ : x<q
  · exact ⟨r,hcore r hlR le_rfl,by omega,by omega⟩
  · exact ⟨q,hq,by omega,by omega⟩

/-- Pure monotone ordered-window accounting. The forbidden three windows
can include their endpoints; their intersections with the retained
bands then have no selected points. -/
theorem four_band_membership (S : AddSubmonoid ℕ)
    {a b E l₈ u₈ l₇ u₇ l₆ u₆ C z : ℕ}
    (hz : z∈S) (hzA : a≤z) (hzC : z≤C)
    (hmax : ∀ t∈S, t≤E → t≤b)
    (he : l₈≤E)
    (h8 : ∀ t, l₈≤t → t≤u₈ → t∉S)
    (h7 : ∀ t, l₇≤t → t≤u₇ → t∉S)
    (h6 : ∀ t, l₆≤t → t≤u₆ → t∉S) :
    z∈Finset.Icc a b ∨ z∈Finset.Icc u₈ l₇ ∨
      z∈Finset.Icc u₇ l₆ ∨ z∈Finset.Icc u₆ C := by
  by_cases hz8 : z≤l₈
  · exact Or.inl (Finset.mem_Icc.mpr ⟨hzA,hmax z hz (hz8.trans he)⟩)
  have h8' : u₈≤z := by
    by_contra! hv
    exact h8 z (by omega) hv.le hz
  by_cases hz7 : z≤l₇
  · exact Or.inr (Or.inl (Finset.mem_Icc.mpr ⟨h8',hz7⟩))
  have h7' : u₇≤z := by
    by_contra! hv
    exact h7 z (by omega) hv.le hz
  by_cases hz6 : z≤l₆
  · exact Or.inr (Or.inr (Or.inl (Finset.mem_Icc.mpr ⟨h7',hz6⟩)))
  have h6' : u₆≤z := by
    by_contra! hv
    exact h6 z (by omega) hv.le hz
  exact Or.inr (Or.inr (Or.inr (Finset.mem_Icc.mpr ⟨h6',hzC⟩)))

end JSP000299.Certificates.CentralDense
