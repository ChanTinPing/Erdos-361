import JSP000299.SemigroupRealization

open scoped Classical
namespace JSP000299

private theorem positivePrefix_le_repeatExtremum (S : AddSubmonoid ℕ) {M n : ℕ}
    (hn : n∉S) :
    ((Finset.Icc 1 M).filter (·∈S)).card ≤ repeatExtremum M n := by
  let P := (Finset.Icc 1 M).filter (·∈S)
  have H : P ∈ repeatAvoiders M n := by
    simp only [repeatAvoiders,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _,fun h => hn ((AddSubmonoid.closure_le.mpr
      (fun x hx => (Finset.mem_filter.mp hx).2)) h)⟩
  exact Finset.le_sup H

private theorem symmetricCompletion_contains (n : ℕ) (S : AddSubmonoid ℕ)
    (hn : 0 < n) (hnS : n∉S) : S ≤ symmetricCompletion n S hn hnS := by
  intro x hx
  by_cases hl : 2*x < n
  · exact (symmetricCompletion_mem_low n S hn hnS hl).mpr hx
  by_cases hx' : n < x
  · exact symmetricCompletion_mem_above n S hn hnS hx'
  have hmid : 2*x≠n := fun He => hnS (show n∈S from He ▸
    (show 2*x∈S by simpa only [two_mul] using S.add_mem hx hx))
  have h : 2*(n-x) < n := by omega
  have hc := symmetricCompletion_mem_partner n S hn hnS h
  rw [show n-(n-x)=x by omega] at hc
  apply hc.mpr
  intro hs
  exact hnS (show n∈S from (show x+(n-x)=n by omega) ▸ S.add_mem hx hs)

/-- Exact positive-prefix count after symmetric completion. The two
integer endpoints are explicit, so the even midpoint and all cap floor
effects are included rather than swept into a parity convention. -/
theorem symmetricCompletion_prefix_count (n M : ℕ) (S : AddSubmonoid ℕ)
    (hn : 0 < n) (hnS : n∉S) (hM : M < n) (hband : n-M ≤ (n-1)/2+1) :
    ((Finset.Icc 1 M).filter (·∈symmetricCompletion n S hn hnS)).card =
      ((Finset.Icc 1 (n-M-1)).filter (·∈S)).card+((n-1)/2+1-(n-M)) := by
  let h := (n-1)/2
  let L := n-M
  let T := symmetricCompletion n S hn hnS
  let A := (Finset.Icc 1 (L-1)).filter (·∈S)
  let I := Finset.Icc L h
  let B := I.filter (·∈S)
  let C := I.filter (·∉S)
  let H := C.image (fun x => n-x)
  let P := (Finset.Icc 1 M).filter (·∈T)
  have hL0 : 0 < L := by dsimp [L]; omega
  have hLh : L ≤ h+1 := hband
  have hhM : h ≤ M := by dsimp [L,h] at *; omega
  have hmem : P=A∪(B∪H) := by
    ext x
    change x∈P ↔ x∈A∪(B∪H)
    simp only [Finset.mem_union,P,A,B,H,C,I,Finset.mem_image,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hx0,hxM⟩,hx⟩
      by_cases hl : 2*x < n
      · have hxS := (symmetricCompletion_mem_low n S hn hnS hl).mp hx
        have hxh : x ≤ h := by dsimp [h]; omega
        by_cases hLx : L ≤ x
        · exact Or.inr (Or.inl ⟨⟨hLx,hxh⟩,hxS⟩)
        · exact Or.inl ⟨⟨hx0,by omega⟩,hxS⟩
      have hmid : 2*x≠n := fun He => symmetricCompletion_not_mem_midpoint n S hn hnS He hx
      have hy : 2*(n-x) < n := by omega
      have hp := symmetricCompletion_mem_partner n S hn hnS hy
      have heq : n-(n-x)=x := by omega
      rw [heq] at hp
      exact Or.inr (Or.inr ⟨n-x,⟨⟨by dsimp [L]; omega,by dsimp [h]; omega⟩,hp.mp hx⟩,heq⟩)
    · rintro (⟨⟨h0,hxL⟩,hxS⟩ | ⟨⟨hLx,hxh⟩,hxS⟩ | ⟨y,⟨⟨hyL,hyh⟩,hyn⟩,rfl⟩)
      · have hl : 2*x < n := by dsimp [h] at *; omega
        exact ⟨⟨h0,by omega⟩,(symmetricCompletion_mem_low n S hn hnS hl).mpr hxS⟩
      · have hl : 2*x < n := by dsimp [h] at *; omega
        exact ⟨⟨by omega,hxh.trans hhM⟩,(symmetricCompletion_mem_low n S hn hnS hl).mpr hxS⟩
      · have hl : 2*y < n := by dsimp [h] at *; omega
        exact ⟨⟨by omega,by dsimp [L] at *; omega⟩,(symmetricCompletion_mem_partner n S hn hnS hl).mpr hyn⟩
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x hA hB
    have he := (Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1).2
    have hf := (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).1
    omega)
  have hLH (x : ℕ) (hx : x∈H) : h < x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    dsimp [h] at *
    omega
  have hAH : Disjoint A H := Finset.disjoint_left.mpr (by
    intro x hA hH
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hA).1).2
    have hh := hLH x hH
    omega)
  have hBH : Disjoint B H := Finset.disjoint_left.mpr (by
    intro x hB hH
    exact not_lt_of_ge ((Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).2) (hLH x hH))
  have hUH : Disjoint A (B∪H) := Finset.disjoint_left.mpr (by
    intro x hA hU
    rcases Finset.mem_union.mp hU with hx|hx
    · exact Finset.disjoint_left.mp hAB hA hx
    · exact Finset.disjoint_left.mp hAH hA hx)
  have hHC : H.card=C.card := Finset.card_image_of_injOn (by
    intro x hx y hy he
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    change n-x=n-y at he
    dsimp [h] at *
    omega)
  have hBC : B.card+C.card=I.card := Finset.card_filter_add_card_filter_not (s := I) (fun x => x∈S)
  change P.card=A.card+(h+1-L)
  rw [hmem,Finset.card_union_of_disjoint hUH,Finset.card_union_of_disjoint hBH,hHC,hBC]
  simp only [I,Nat.card_Icc]

/-- Exact discrete cap reflection on repeated-sum extrema, from completing
an actual semigroup on each side of the inequality. -/
theorem repeatExtremum_reflect_cap {n M : ℕ} (hn : 0 < n) (hM : M < n)
    (hband : n-M ≤ (n-1)/2+1) :
    repeatExtremum M n =
      repeatExtremum (n-M-1) n+((n-1)/2+1-(n-M)) := by
  apply le_antisymm
  · obtain ⟨S,hnS,_,hS⟩ := exists_cofinite_maximizer (M:=M) hn
    let T := symmetricCompletion n S hn hnS
    have hup : ((Finset.Icc 1 M).filter (·∈S)).card ≤ ((Finset.Icc 1 M).filter (·∈T)).card := by
      apply Finset.card_le_card
      intro x hx
      have H := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨H.1,symmetricCompletion_contains n S hn hnS H.2⟩
    rw [hS,symmetricCompletion_prefix_count n M S hn hnS hM hband] at hup
    exact hup.trans (Nat.add_le_add_right (positivePrefix_le_repeatExtremum S hnS) _)
  · obtain ⟨S,hnS,_,hS⟩ := exists_cofinite_maximizer (M:=n-M-1) hn
    have H := positivePrefix_le_repeatExtremum (M:=M) _
      (symmetricCompletion_not_mem_target n S hn hnS)
    rwa [symmetricCompletion_prefix_count n M S hn hnS hM hband,hS] at H

end JSP000299
