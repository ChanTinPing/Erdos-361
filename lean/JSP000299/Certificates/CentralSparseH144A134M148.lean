import JSP000299.Certificates.CentralSparseH144A134M148Physical0
import JSP000299.Certificates.CentralSparseH144A134M148Physical1
import JSP000299.Certificates.CentralSparseH144A134M148Physical2
import JSP000299.Certificates.CentralSparseH144A134M148Physical3
import JSP000299.Certificates.CentralSparseH144A134M148Physical4
import JSP000299.Certificates.CentralSparseH144A134M148Physical5
import JSP000299.Certificates.CentralSparseH144A134M148Physical6
import JSP000299.Certificates.CentralSparseH144A134M148Physical7

import JSP000299.Certificates.CentralSparseH144A134M148Verified
import JSP000299.Certificates.CentralSparseFamilyRaw

namespace JSP000299.Certificates.CentralSparseH144A134M148
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem conditional (x : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ x (originalIndex i)) (hc : ∀ i, x (originalIndex i) ≤ cert.cap)
    (hr : ∀ j, SparseTerms.value (x ∘ originalIndex) (cert.rows j) ≤ cert.rhs j) :
    x 0 ≤ ((142477/142560) : ℚ) := by
  simpa only [show originalIndex (0 : Fin 333) = 0 from rfl, Function.comp_apply] using
    cert.soundAt (i := 0) (by intro; rfl) verified ⟨hn, hc, hr⟩

end JSP000299.Certificates.CentralSparseH144A134M148

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

open Filter Topology

namespace JSP000299.Certificates.CentralSparseH144A134M148

theorem physical (F : ℝ→ℝ) (sP : CentralSparseBox F ((67)/72 : ℝ) ((15)/16 : ℝ) ((37)/36 : ℝ) ((149)/144 : ℝ)) :
    F (37/9 : ℝ) ≤ ((142477)/142560 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 144
  let h := sP.base
  have hn (i : Fin 333) : 0≤p (originalIndex i) := h.nonneg _
  have hc (i : Fin 333) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := h.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/144)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (j : Fin 332) : SparseTerms.value (p ∘ originalIndex) (cert.rows j) ≤ cert.rhs j := by
    by_cases h0 : j.val<42
    · let i : Fin 42 := ⟨j.val-0,by omega⟩
      have e : (⟨i.val+0,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_0 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+0,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+0,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h42 : j.val<84
    · let i : Fin 42 := ⟨j.val-42,by omega⟩
      have e : (⟨i.val+42,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_42 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+42,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+42,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h84 : j.val<126
    · let i : Fin 42 := ⟨j.val-84,by omega⟩
      have e : (⟨i.val+84,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_84 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+84,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+84,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h126 : j.val<168
    · let i : Fin 42 := ⟨j.val-126,by omega⟩
      have e : (⟨i.val+126,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_126 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+126,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+126,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h168 : j.val<210
    · let i : Fin 42 := ⟨j.val-168,by omega⟩
      have e : (⟨i.val+168,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_168 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+168,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+168,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h210 : j.val<252
    · let i : Fin 42 := ⟨j.val-210,by omega⟩
      have e : (⟨i.val+210,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_210 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+210,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+210,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    by_cases h252 : j.val<294
    · let i : Fin 42 := ⟨j.val-252,by omega⟩
      have e : (⟨i.val+252,by have hi := i.isLt; omega⟩:Fin 332)=j := by
        apply Fin.ext
        dsimp [i] <;> omega
      have ih := physical_rows_252 F sP i
      change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+252,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+252,by have hi := i.isLt; omega⟩ at ih
      rwa [e] at ih
    let i : Fin 38 := ⟨j.val-294,by omega⟩
    have e : (⟨i.val+294,by have hi := i.isLt; omega⟩:Fin 332)=j := by
      apply Fin.ext
      dsimp [i] <;> omega
    have ih := physical_rows_294 F sP i
    change SparseTerms.value (p ∘ originalIndex) (cert.rows ⟨i.val+294,by have hi := i.isLt; omega⟩)≤cert.rhs ⟨i.val+294,by have hi := i.isLt; omega⟩ at ih
    rwa [e] at ih
  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

/-- Fully raw sparse-side upper bound at this authentic grid cell. -/
theorem eventually_integer_upper
    (S : ℕ→AddSubmonoid ℕ) (scale : ℕ→ℝ) (n a m : ℕ→ℕ)
    (hs : Filter.Tendsto scale Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0<ε)
    (hbox : ∀ᶠ k in Filter.atTop, (a k:ℝ)/scale k ∈ Set.Icc ((67)/72 : ℝ) ((15)/16 : ℝ) ∧
                           (m k:ℝ)/scale k ∈ Set.Icc ((37)/36 : ℝ) ((149)/144 : ℝ))
    (hsparse : ∀ ζ : ℝ, 0<ζ → ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (centralEarlyCap scale a k)).card:ℝ)/scale k ≤ (281:ℝ)/2970+ζ)
    (hn : ∀ᶠ k in Filter.atTop, n k∉S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in Filter.atTop, d∣n k)
    (hamem : ∀ᶠ k in Filter.atTop, a k∈S k) (hmmem : ∀ᶠ k in Filter.atTop, m k∈S k)
    (hmin : ∀ᶠ k in Filter.atTop, ∀ x : ℕ, x∈S k → 0<x → a k≤x)
    (hmax : ∀ᶠ k in Filter.atTop, m k≤centralEarlyCap scale a k ∧
      ∀ x : ℕ, x∈S k → x≤centralEarlyCap scale a k → x≤m k)
    (hN : Filter.Tendsto (fun k => (n k:ℝ)/scale k) Filter.atTop (𝓝 (28/3))) :
    ∀ᶠ k in Filter.atTop,
      ((JSP000299.closedPrefix (S k) (⌊(37/9 : ℝ)*scale k⌋₊)).card:ℝ)/scale k < 1+ε :=
  @eventually_integer_upper_of_sparseBox S scale n a m ((67)/72 : ℝ) ((15)/16 : ℝ) ((37)/36 : ℝ) ((149)/144 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun F sP => (physical F sP).trans (by norm_num))
    hs ε hε hbox hsparse hn hdeep hamem hmmem hmin hmax hN

end JSP000299.Certificates.CentralSparseH144A134M148

#print axioms JSP000299.Certificates.CentralSparseH144A134M148.eventually_integer_upper
