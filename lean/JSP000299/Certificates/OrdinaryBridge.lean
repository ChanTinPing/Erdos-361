import JSP000299.Certificates.OrdinaryRows
import JSP000299.Certificates.OuterStrips

namespace JSP000299.Certificates

def ordinaryInQuarter {n : ℕ} (i : Fin n) : Fin (4*n-3) :=
  ⟨4*i.val, by have := i.isLt; omega⟩

theorem ordinaryInQuarter_time {n : ℕ} (β : ℝ) (i : Fin n) :
    threshold β (ordinaryInQuarter i) = ordinaryTime β i := by
  simp only [threshold, ordinaryInQuarter, ordinaryTime, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem QuarterWindowProfile.toOrdinary {n : ℕ} {β : ℝ} {z : Fin (4*n-3) → ℝ}
    (p : QuarterWindowProfile β z) : OrdinaryProfile β (z ∘ ordinaryInQuarter) := by
  refine ⟨fun i => p.nonneg _, fun i => p.periodCap _, ?_, ?_, ?_⟩
  · intro i
    have hs := p.spanCap (ordinaryInQuarter i)
    have eq : (↑(ordinaryInQuarter i).val : ℝ)/4+1 = (i.val:ℝ)+1 := by
      simp only [ordinaryInQuarter, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [eq] at hs
  · intro I hI hT
    have hh : 2 ≤ (I.map (@ordinaryInQuarter n)).length := by simpa using hI
    have hT' : ((I.map (@ordinaryInQuarter n)).map (threshold β)).sum ≤ 28/3+β := by
      simpa only [List.map_map, Function.comp_def, ordinaryInQuarter_time] using hT
    simpa only [List.map_map] using p.window (I.map (@ordinaryInQuarter n)) hh hT'
  · intro i k hk
    have he := p.endpoint (ordinaryInQuarter i) 0 k hk
    simpa only [Function.comp_apply, Nat.cast_zero, zero_mul, sub_zero, ordinaryInQuarter_time, div_div] using he

theorem QuarterWindowFamily.ordinary {β : ℝ} {z : ℕ → ℝ} (p : QuarterWindowFamily β z)
    (hβ : 0≤β) (n : ℕ) (hn : 0<n) (hc : (n:ℝ)*β ≤ 37/9) :
    OrdinaryProfile β (fun i : Fin n => z (4*i.val)) := by
  have hP : QuarterWindowProfile β (fun i : Fin (4*n-3) => z i.val) := by
    apply p
    intro i
    have hI : i.val ≤ 4*(n-1) := by obtain h := i.isLt; omega
    have hI' : (i.val:ℝ) ≤ 4*((n:ℝ)-1) := by
      have hh : i.val + 4 ≤ 4*n := by omega
      have hhr : (i.val:ℝ)+4 ≤ 4*(n:ℝ) := by exact_mod_cast hh
      linarith only [hhr]
    have hm := mul_le_mul_of_nonneg_right hI' hβ
    have hr : 4*((n:ℝ)-1)*β = 4*((n:ℝ)*β-β) := by ring
    unfold threshold
    linarith only [hc,hm,hr]
  exact hP.toOrdinary

end JSP000299.Certificates
