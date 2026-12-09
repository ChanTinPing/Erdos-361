import JSP000299.Certificates.CentralSparse0Join
import JSP000299.Certificates.CentralFiniteCover
import JSP000299.Certificates.CentralSparseH144A134M149
import JSP000299.Certificates.CentralSparseH144A135M148
import JSP000299.Certificates.CentralSparseH288A270M299
import JSP000299.Certificates.CentralSparseH288A271M298
import JSP000299.Certificates.CentralSparseH288A271M299

open Filter Topology

namespace JSP000299.Certificates.CentralDense

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

noncomputable def coords : Fin 7→ℝ×ℝ×ℝ×ℝ := ![
  ((134:ℝ)/144,(135:ℝ)/144,(148:ℝ)/144,(149:ℝ)/144),
  ((134:ℝ)/144,(135:ℝ)/144,(149:ℝ)/144,(150:ℝ)/144),
  ((135:ℝ)/144,(136:ℝ)/144,(148:ℝ)/144,(149:ℝ)/144),
  ((270:ℝ)/288,(271:ℝ)/288,(298:ℝ)/288,(299:ℝ)/288),
  ((270:ℝ)/288,(271:ℝ)/288,(299:ℝ)/288,(300:ℝ)/288),
  ((271:ℝ)/288,(272:ℝ)/288,(298:ℝ)/288,(299:ℝ)/288),
  ((271:ℝ)/288,(272:ℝ)/288,(299:ℝ)/288,(300:ℝ)/288)]

def InLowBox (i : Fin 7) (A M : ℝ) : Prop :=
  (coords i).1≤A ∧ A≤(coords i).2.1 ∧ (coords i).2.2.1≤M ∧ M≤(coords i).2.2.2

theorem low_box_cover (A M : ℝ) (ha : (134:ℝ)/144≤A) (hA : A≤136/144)
    (hm : (148:ℝ)/144≤M) (hM : M≤150/144) : ∃ i, InLowBox i A M := by
  by_cases da : A≤135/144
  · by_cases dm : M≤149/144
    · exact ⟨0,by change (134:ℝ)/144≤A ∧ A≤135/144 ∧ (148:ℝ)/144≤M ∧ M≤149/144; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
    · exact ⟨1,by change (134:ℝ)/144≤A ∧ A≤135/144 ∧ (149:ℝ)/144≤M ∧ M≤150/144; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
  · by_cases dm : M≤149/144
    · exact ⟨2,by change (135:ℝ)/144≤A ∧ A≤136/144 ∧ (148:ℝ)/144≤M ∧ M≤149/144; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
    · by_cases da' : A≤271/288
      · by_cases dm' : M≤299/288
        · exact ⟨3,by change (270:ℝ)/288≤A ∧ A≤271/288 ∧ (298:ℝ)/288≤M ∧ M≤299/288; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
        · exact ⟨4,by change (270:ℝ)/288≤A ∧ A≤271/288 ∧ (299:ℝ)/288≤M ∧ M≤300/288; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
      · by_cases dm' : M≤299/288
        · exact ⟨5,by change (271:ℝ)/288≤A ∧ A≤272/288 ∧ (298:ℝ)/288≤M ∧ M≤299/288; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩
        · exact ⟨6,by change (271:ℝ)/288≤A ∧ A≤272/288 ∧ (299:ℝ)/288≤M ∧ M≤300/288; refine ⟨?_,?_,?_,?_⟩ <;> linarith⟩

/-- All near-equality boxes at once. Only the outstanding numerical
certificate for H144 (134,148) is exposed as a parameter. -/
theorem entire_low_neighborhood
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (checked0 : ∀ F, CentralSparseBox F (134/144) (135/144) (148/144) (149/144) → F C₀≤1)
    (hs : Tendsto scale atTop atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in atTop, (a k:ℝ)/scale k ∈ Set.Icc (134/144:ℝ) (136/144) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc (148/144:ℝ) (150/144))
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hamem : ∀ᶠ k in atTop, a k ∈ S k) (hmmem : ∀ᶠ k in atTop, m k ∈ S k)
    (hmin : ∀ᶠ k in atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀)) :
    ∀ᶠ k in atTop,
      ((JSP000299.closedPrefix (S k) (⌊C₀*scale k⌋₊)).card:ℝ)/scale k < 1+ε := by
  let P (i : Fin 7) (k : ℕ) := InLowBox i ((a k:ℝ)/scale k) ((m k:ℝ)/scale k)
  apply eventually_of_finite_subsequence_cover (P := P)
    (hbox.mono (fun _ h => low_box_cover _ _ h.1.1 h.1.2 h.2.1 h.2.2))
  intro i f hf hi
  have ht := hf.tendsto_atTop
  have aux (A₀ A₁ M₀ M₁ : ℝ)
      (h81 : 8/9≤A₀) (h82 : A₁≤17/18) (h83 : 1≤M₀) (h84 : M₁≤150/144)
      (hC : ∀ F, CentralSparseBox F A₀ A₁ M₀ M₁ → F C₀≤1)
      (hr : ∀ᶠ k in atTop, (a (f k):ℝ)/scale (f k) ∈ Set.Icc A₀ A₁ ∧
                            (m (f k):ℝ)/scale (f k) ∈ Set.Icc M₀ M₁) :=
    eventually_integer_upper_of_low_central_box (S ∘ f) (scale ∘ f) (n ∘ f) (a ∘ f) (m ∘ f)
      h81 h82 h83 h84 hC (hs.comp ht) hε hr (ht.eventually hn)
      (fun d hd => ht.eventually (hdeep d hd)) (ht.eventually hamem) (ht.eventually hmmem)
      (ht.eventually hmin) (ht.eventually hmax) (hN.comp ht)
  fin_cases i
  · exact aux (134/144) (135/144) (148/144) (149/144)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) checked0
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (134/144) (135/144) (149/144) (150/144)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => (CentralSparseH144A134M149.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (135/144) (136/144) (148/144) (149/144)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => (CentralSparseH144A135M148.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (270/288) (271/288) (298/288) (299/288)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => CentralSparse0.sparseBox_upper F (by convert q using 1 <;> norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (270/288) (271/288) (299/288) (300/288)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => (CentralSparseH288A270M299.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (271/288) (272/288) (298/288) (299/288)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => (CentralSparseH288A271M298.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))
  · exact aux (271/288) (272/288) (299/288) (300/288)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun F q => (CentralSparseH288A271M299.physical F (by convert q using 1 <;> norm_num)).trans (by norm_num))
      (hi.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩))

end JSP000299.Certificates.CentralDense

#print axioms JSP000299.Certificates.CentralDense.entire_low_neighborhood
