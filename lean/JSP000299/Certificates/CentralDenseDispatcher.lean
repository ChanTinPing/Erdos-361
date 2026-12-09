import JSP000299.Certificates.CentralDenseFinite

open scoped BigOperators

namespace JSP000299.Certificates.CentralDense

/-- A normalized finite window bound turns a real trichotomy into the
integer choice of two smallest-hole slots. The fixed slack thresholds
are deliberately loose so that the asymptotic proof tolerates a bounded
number of integer endpoint corrections. -/
theorem mixed_witness_from_band_statistics {k : ℕ} (hk : 4≤k)
    (S : AddSubmonoid ℕ) (T : Fin 4→Finset ℕ) (a b : Fin 4→ℕ)
    (f : Fin k→Fin 4) {g : ℕ} {s : ℝ}
    (hs : 0<s) (hInv : 1/s≤1/1000)
    (hab : ∀ j, a j≤b j) (hT : ∀ j z, z∈T j → z∈S)
    (hB : ∀ j, T j⊆Finset.Icc (a j) (b j)) (hb : ∀ j, b j∈T j)
    (hg : ∀ j, BackwardGap (T j) (a j) (b j) g) (hgn : (g:ℝ)/s<92/1000)
    (hmass : ∀ j, 93/1000<((T j).card:ℝ)/s)
    (hmassOther : ∀ j, j≠0 → 149/1000<((T j).card:ℝ)/s)
    (hD0 : (physicalHoles (T 0) (a 0) (b 0):ℝ)/s<16/1000)
    (hZero : ∃ u, f u=0)
    (hCheap : ∃ u v, u≠v ∧
      (physicalHoles (T (f u)) (a (f u)) (b (f u)):ℝ)/s<92/1000 ∧
      (physicalHoles (T (f v)) (a (f v)) (b (f v)):ℝ)/s<92/1000) :
    ∃ pay : ℕ, (pay:ℝ)/s<108/1000 ∧
      2*pay≤∑ i, physicalHoles (T (f i)) (a (f i)) (b (f i)) ∧
      ∀ z, (∑ i,a (f i))+pay≤z → z+pay≤∑ i,b (f i) → z∈S := by
  classical
  let U : Finset (Fin k) := Finset.univ
  let d (i : Fin k) := physicalHoles (T (f i)) (a (f i)) (b (f i))
  have hU : 4≤U.card := by simpa only [U,Finset.card_univ,Fintype.card_fin] using hk
  obtain ⟨i,hi,j,hj,hf,hjmin,hhalf⟩ := choose_two_smallest_holes U d hU
  obtain ⟨u,hu⟩ := hZero
  have hiD : (d i:ℝ)/s<16/1000 := by
    have hmin := hf u (Finset.mem_univ _)
    have hl : (d i:ℝ)≤(d u:ℝ) := by exact_mod_cast hmin
    have hdU : (d u:ℝ)/s<16/1000 := by simpa only [d,hu] using hD0
    exact (div_le_div_of_nonneg_right hl hs.le).trans_lt hdU
  obtain ⟨u,v,huv,huD,hvD⟩ := hCheap
  have hjD : (d j:ℝ)/s<92/1000 := by
    obtain ⟨t,ht,htD⟩ : ∃ t∈U.erase i, (d t:ℝ)/s<92/1000 := by
      by_cases hui : u=i
      · exact ⟨v,Finset.mem_erase.mpr ⟨fun he => huv (hui.trans he.symm),
          Finset.mem_univ _⟩,hvD⟩
      · exact ⟨u,Finset.mem_erase.mpr ⟨hui,Finset.mem_univ _⟩,huD⟩
    have hdo : (d j:ℝ)≤(d t:ℝ) := by exact_mod_cast hjmin t ht
    exact (div_le_div_of_nonneg_right hdo hs.le).trans_lt htD
  let pay := d i+d j
  have hpay : (pay:ℝ)/s<108/1000 := by
    simp only [pay,Nat.cast_add,add_div]
    linarith only [hiD,hjD]
  have hiH := physicalHoles_add_card (hB (f i))
  have hjH := physicalHoles_add_card (hB (f j))
  change d i+(T (f i)).card=b (f i)+1-a (f i) at hiH
  change d j+(T (f j)).card=b (f j)+1-a (f j) at hjH
  have hiAB := hab (f i)
  have hjAB := hab (f j)
  have hiMass := hmass (f i)
  have hjMass := hmass (f j)
  have hcI : d j+1≤(T (f i)).card := by
    have H : ((d j:ℝ)+1)/s≤((T (f i)).card:ℝ)/s := by
      rw [add_div]; linarith only [hjD,hInv,hiMass]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 H
  have hcJ : d i+1≤(T (f j)).card := by
    have H : ((d i:ℝ)+1)/s≤((T (f j)).card:ℝ)/s := by
      rw [add_div]; linarith only [hiD,hInv,hjMass]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 H
  have hDense : pay≤min (b (f i)-a (f i)) (b (f j)-a (f j)) := by
    dsimp only [pay]
    exact le_min (by omega) (by omega)
  have hWidthAux : g+pay+2≤(T (f i)).card+(T (f j)).card := by
    have H : ((g:ℝ)+(pay:ℝ)+2)/s≤(((T (f i)).card:ℝ)+((T (f j)).card:ℝ))/s := by
      simp only [add_div]
      have hinv2 : (2:ℝ)/s≤2/1000 := by rw [show (2:ℝ)=2*1 by norm_num,mul_div_assoc]; linarith only [hInv]
      by_cases h0 : f i=0 ∧ f j=0
      · have hpp : (pay:ℝ)/s<32/1000 := by
          simp only [pay,d,h0.1,h0.2,Nat.cast_add,add_div]
          linarith only [hD0]
        linarith only [hinv2,hgn,hpp,hiMass,hjMass]
      · by_cases hi0 : f i=0
        · have hjx : f j≠0 := fun h => h0 ⟨hi0,h⟩
          have hm' := hmassOther (f j) hjx
          linarith only [hinv2,hgn,hpay,hiMass,hm']
        · have hm' := hmassOther (f i) hi0
          linarith only [hinv2,hgn,hpay,hm',hjMass]
    exact_mod_cast (div_le_div_iff_of_pos_right hs).1 H
  have hWide : a (f i)+a (f j)+2*pay+g≤b (f i)+b (f j) := by
    dsimp only [pay] at hWidthAux ⊢
    omega
  have hcore := mixed_slots_true_core S U (T ∘ f) (a ∘ f) (b ∘ f) hi hj
    (fun j => hab (f j)) (fun j => hT (f j)) (fun j => hB (f j)) (fun j => hb (f j))
    (fun j => hg (f j)) hDense hWide
  exact ⟨pay,hpay,hhalf,hcore⟩

end JSP000299.Certificates.CentralDense
