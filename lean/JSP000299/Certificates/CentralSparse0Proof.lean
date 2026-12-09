import JSP000299.Certificates.CentralSparse0Rows00
import JSP000299.Certificates.CentralSparse0Rows01
import JSP000299.Certificates.CentralSparse0Rows02
import JSP000299.Certificates.CentralSparse0Rows03
import JSP000299.Certificates.CentralSparse0Rows04
import JSP000299.Certificates.CentralSparse0Rows05
import JSP000299.Certificates.CentralSparse0Rows06
import JSP000299.Certificates.CentralSparse0Rows07
import JSP000299.Certificates.CentralSparse0Rows08
import JSP000299.Certificates.CentralSparse0Rows09

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
namespace JSP000299.Certificates.CentralSparse0

theorem physical (F : ℝ→ℝ) (sP : PhysicalProfile F) :
    F (37/9 : ℝ) ≤ ((665213)/665280 : ℚ) := by
  let p : ℕ→ℝ := prefixAt F (37/9 : ℝ) 288
  have hn (i : Fin 331) : 0≤p (originalIndex i) := sP.base.nonneg _
  have hc (i : Fin 331) : p (originalIndex i) ≤ (cert.cap:ℝ) := by
    have hh := sP.base.cap ((37/9:ℝ) - (↑(originalIndex i):ℝ)/288)
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    simpa [p,prefixAt,cert] using hh
  have hr (i : Fin 331) : SparseTerms.value (p ∘ originalIndex) (cert.rows i) ≤ cert.rhs i := by
    change physicalRow F i
    have hi := i.isLt
    by_cases hb00 : i.val < 36
    · let j : Fin 36 := ⟨i.val-0, by omega⟩
      have h := rows00 F sP j
      have e : (⟨0+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb01 : i.val < 72
    · let j : Fin 36 := ⟨i.val-36, by omega⟩
      have h := rows01 F sP j
      have e : (⟨36+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb02 : i.val < 108
    · let j : Fin 36 := ⟨i.val-72, by omega⟩
      have h := rows02 F sP j
      have e : (⟨72+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb03 : i.val < 144
    · let j : Fin 36 := ⟨i.val-108, by omega⟩
      have h := rows03 F sP j
      have e : (⟨108+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb04 : i.val < 180
    · let j : Fin 36 := ⟨i.val-144, by omega⟩
      have h := rows04 F sP j
      have e : (⟨144+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb05 : i.val < 216
    · let j : Fin 36 := ⟨i.val-180, by omega⟩
      have h := rows05 F sP j
      have e : (⟨180+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb06 : i.val < 252
    · let j : Fin 36 := ⟨i.val-216, by omega⟩
      have h := rows06 F sP j
      have e : (⟨216+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb07 : i.val < 288
    · let j : Fin 36 := ⟨i.val-252, by omega⟩
      have h := rows07 F sP j
      have e : (⟨252+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    by_cases hb08 : i.val < 324
    · let j : Fin 36 := ⟨i.val-288, by omega⟩
      have h := rows08 F sP j
      have e : (⟨288+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
        apply Fin.ext; dsimp [j]; omega
      exact e ▸ h
    let j : Fin 7 := ⟨i.val-324, by omega⟩
    have h := rows09 F sP j
    have e : (⟨324+j.val, by have := j.isLt; omega⟩ : Fin 331)=i := by
      apply Fin.ext; dsimp [j]; omega
    exact e ▸ h
  simpa only [p,prefixAt,Nat.cast_zero,zero_div,sub_zero] using conditional p hn hc hr

end JSP000299.Certificates.CentralSparse0
