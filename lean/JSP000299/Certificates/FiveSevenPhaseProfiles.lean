import JSP000299.Certificates.FiveSevenPhaseBatch00
import JSP000299.Certificates.FiveSevenPhaseBatch01
import JSP000299.Certificates.FiveSevenPhaseBatch02
import JSP000299.Certificates.FiveSevenPhaseBatch03
import JSP000299.Certificates.FiveSevenPhaseBatch04
import JSP000299.Certificates.FiveSevenPhaseBatch05
import JSP000299.Certificates.FiveSevenPhaseBatch06
import JSP000299.Certificates.FiveSevenPhaseBatch07
import JSP000299.Certificates.FiveSevenPhaseBatch08
import JSP000299.Certificates.FiveSevenPhaseBatch09
import JSP000299.Certificates.FiveSevenPhaseBatch10
import JSP000299.Certificates.FiveSevenActualOrdinary

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates.FiveSeven

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

theorem phaseTime_aligned {C A : ℝ} {Q : ℕ} (hq : 0<Q) (i : ℕ) :
    phaseTime C A Q (Q*i) = C-(i:ℝ)*A := by
  have h := phaseTime_add C A hq 0 i
  simpa [phaseTime] using h

theorem phase_mass {F : ℝ→ℝ} {A : ℝ} {Q : ℕ} (hq : 0<Q) (L : ℕ)
    (hT : F (C₀-(L:ℝ)*A)=0) :
    (∑ j∈Finset.range L,(aperyMass F A ∘ phaseTime C₀ A Q) (Q*j))=F C₀ := by
  simp only [Function.comp_apply,phaseTime_aligned hq]
  rw [apery_ladder_sum,hT,sub_zero]

structure AlignedPhaseGrid (m L : ℕ) where
  boundary : Fin (m+1)→ℚ
  checked : ∀ (i : Fin m) {A : ℝ} {F : ℝ→ℝ},
    (boundary i.castSucc:ℝ)≤A → A≤(boundary i.succ:ℝ) →
    (∀ Q : ℕ,0<Q→TruePhaseProfile N₀ C₀ A Q (aperyMass F A ∘ phaseTime C₀ A Q)) →
    F (C₀-(L:ℝ)*A)=0 → F C₀≤1

theorem AlignedPhaseGrid.bound {m L : ℕ} (d : AlignedPhaseGrid m L) (hpos : 0<m)
    {A : ℝ} {F : ℝ→ℝ} (hLo : (d.boundary 0:ℝ)≤A) (hHi : A≤(d.boundary (Fin.last m):ℝ))
    (hP : ∀ Q : ℕ,0<Q→TruePhaseProfile N₀ C₀ A Q (aperyMass F A ∘ phaseTime C₀ A Q))
    (hT : F (C₀-(L:ℝ)*A)=0) : F C₀≤1 := by
  let b (k : ℕ) : ℝ := if h : k<m+1 then (d.boundary ⟨k,h⟩:ℝ) else 0
  have he (j : Fin (m+1)) : b j.val=(d.boundary j:ℝ) := by simp only [b,dif_pos j.isLt]
  have h0 : b 0≤A := by rw [←he (0 : Fin (m+1))] at hLo; simpa only [Fin.val_zero] using hLo
  have hm : A≤b m := by rw [←he (Fin.last m)] at hHi; simpa only [Fin.val_last] using hHi
  obtain ⟨i,hi,hl,hr⟩ := exists_adjacent b A m hpos h0 hm
  let j : Fin m := ⟨i,hi⟩
  have hl' : (d.boundary j.castSucc:ℝ)≤A := by rw [←he j.castSucc]; exact hl
  have hr' : A≤(d.boundary j.succ:ℝ) := by rw [←he j.succ]; exact hr
  exact d.checked j hl' hr' hP hT

def firstFivePhaseGrid : AlignedPhaseGrid 16 5 where
  boundary := ![(46 / 63), (983 / 1344), (211 / 288), (2959 / 4032), (247 / 336), (2969 / 4032), (1487 / 2016), (331 / 448), (373 / 504), (427 / 576), (499 / 672), (2999 / 4032), (751 / 1008), (1003 / 1344), (1507 / 2016), (3019 / 4032), (3 / 4)]
  checked i := by
    intro A F hLo hHi hP hT
    fin_cases i
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase000_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase001_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase002_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase003_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase004_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase005_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase006_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase007_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase008_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase009_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase010_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase011_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase012_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase013_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase014_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase015_upper hLo hHi (hP 8 (by decide))

def secondFivePhaseGrid : AlignedPhaseGrid 16 5 where
  boundary := ![(7 / 9), (1009 / 1296), (505 / 648), (337 / 432), (253 / 324), (1013 / 1296), (169 / 216), (1015 / 1296), (127 / 162), (113 / 144), (509 / 648), (1019 / 1296), (85 / 108), (1021 / 1296), (511 / 648), (341 / 432), (64 / 81)]
  checked i := by
    intro A F hLo hHi hP hT
    fin_cases i
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase016_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase017_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase018_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase019_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase020_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase021_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase022_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 5 hT) ▸ alignedPhase023_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase024_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase025_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase026_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase027_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase028_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase029_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase030_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 5 hT) ▸ alignedPhase031_upper hLo hHi (hP 24 (by decide))

def sevenPhaseGrid : AlignedPhaseGrid 16 7 where
  boundary := ![(46 / 81), (1721 / 3024), (2587 / 4536), (5185 / 9072), (433 / 756), (5207 / 9072), (2609 / 4536), (83 / 144), (655 / 1134), (5251 / 9072), (877 / 1512), (5273 / 9072), (1321 / 2268), (1765 / 3024), (379 / 648), (5317 / 9072), (37 / 63)]
  checked i := by
    intro A F hLo hHi hP hT
    fin_cases i
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase032_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase033_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase034_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase035_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase036_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase037_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase038_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase039_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 7 hT) ▸ alignedPhase040_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 7 hT) ▸ alignedPhase041_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=24) (by decide) 7 hT) ▸ alignedPhase042_upper hLo hHi (hP 24 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase043_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase044_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase045_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase046_upper hLo hHi (hP 8 (by decide))
    · exact (phase_mass (Q:=8) (by decide) 7 hT) ▸ alignedPhase047_upper hLo hHi (hP 8 (by decide))

/-- At the actual integer-derived cap profile the 48 checked aligned
certificates close all five- and seven-layer phase exceptions. The
single six-layer phase interval remains explicitly open here. -/
theorem five_seven_of_actual
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S r F) (n a : ℕ→ℕ) {A : ℝ}
    (hLo : C₀/8≤A) (hHi : A≤C₀/5)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha0 : ∀ᶠ i in atTop,0<a i) (ha : ∀ᶠ i in atTop,a i∈S i)
    (hmin : ∀ᶠ i in atTop,∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 N₀))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A)) :
    F C₀≤1 ∨ exceptional6 A := by
  rcases ordinary_of_actual p n a hLo hHi hn hd ha0 ha hmin hN hA with h|h
  · exact Or.inl h
  have hPos : 0<A := by linarith only [hLo]
  have hP (Q : ℕ) (hQ : 0<Q) := truePhaseProfile_of_actual p n a
    (by norm_num : C₀<N₀) hPos hQ hn hd ha0 ha hmin hN hA
  have hZero := realized_prefix_vanish_to_least p a hmin hA
  change (exceptional5 A ∨ exceptional6 A ∨ exceptional7 A) at h
  rcases h with h5|h6|h7
  · rcases h5 with h5|h5
    · have ht : F (C₀-(5:ℝ)*A)=0 := by
        apply hZero
        norm_num at h5 ⊢
        linarith only [h5.1]
      exact Or.inl (firstFivePhaseGrid.bound (by decide) h5.1 h5.2 hP ht)
    · have ht : F (C₀-(5:ℝ)*A)=0 := by
        apply hZero
        norm_num at h5 ⊢
        linarith only [h5.1]
      exact Or.inl (secondFivePhaseGrid.bound (by decide) h5.1 h5.2 hP ht)
  · exact Or.inr h6
  · have ht : F (C₀-(7:ℝ)*A)=0 := by
      apply hZero
      norm_num at h7 ⊢
      linarith only [h7.1]
    exact Or.inl (sevenPhaseGrid.bound (by decide) h7.1 h7.2 hP ht)

#print axioms five_seven_of_actual

end JSP000299.Certificates.FiveSeven
