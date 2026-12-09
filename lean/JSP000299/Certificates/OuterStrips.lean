import JSP000299.Certificates.Grid
import JSP000299.Certificates.OuterBatch0
import JSP000299.Certificates.OuterBatch1
import JSP000299.Certificates.OuterBatch2
import JSP000299.Certificates.OuterBatch3

open scoped BigOperators
namespace JSP000299.Certificates

/-- A physical quarter-window profile may be restricted to each finite
collection of nonempty thresholds. This is the interface for semigroup limits. -/
def QuarterWindowFamily (β : ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, (∀ i : Fin d, β ≤ threshold β i) →
    QuarterWindowProfile β (fun i : Fin d => z i.val)

private theorem windowFamily_at (d : ℕ) {β : ℝ} {z : ℕ → ℝ}
    (p : QuarterWindowFamily β z) (hnn : 0 ≤ β)
    (hspan : ((d : ℝ) - 1) * β / 4 + β ≤ (37 : ℝ) / 9) :
    QuarterWindowProfile β (fun i : Fin d => z i.val) := by
  apply p
  intro i
  have hkInt : i.val + 1 ≤ d := i.isLt
  have hk : (i.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkInt
  have hv : (i.val : ℝ) ≤ (d : ℝ) - 1 := by linarith only [hk]
  have hm := mul_le_mul_of_nonneg_right hv hnn
  unfold threshold
  linarith only [hm, hspan]

def fourQuarterLayers (z : ℕ → ℝ) : ℝ :=
  z 0 + z 4 + z 8 + z 12

theorem outerLow_strip {β : ℝ} {z : ℕ → ℝ}
    (hlo : ((37 / 45) : ℝ) ≤ β) (hhi : β ≤ ((101 / 117) : ℝ))
    (p : QuarterWindowFamily β z) : fourQuarterLayers z ≤ 1 := by
  obtain ⟨i, ha, hb⟩ := outerCovers ((37 / 45) : ℝ) ((101 / 117) : ℝ) β hlo hhi
  fin_cases i
  · have ha' : ((37 / 45) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2411 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow00_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((4822 / 4875) : ℝ) := by
      norm_num [AffineDual.value, outerLow00, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2411 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2417 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow01_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((4834 / 4875) : ℝ) := by
      norm_num [AffineDual.value, outerLow01, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2417 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2423 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow02_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((16961 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow02, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2423 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2429 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow03_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17003 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow03, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2429 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((487 / 585) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow04_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3409 / 3510) : ℝ) := by
      norm_num [AffineDual.value, outerLow04, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((487 / 585) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2441 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow05_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17087 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow05, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2441 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2447 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow06_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17129 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow06, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2447 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2453 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow07_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17171 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow07, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2453 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2459 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow08_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17213 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow08, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2459 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((493 / 585) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow09_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3451 / 3510) : ℝ) := by
      norm_num [AffineDual.value, outerLow09, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((493 / 585) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2471 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow10_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17297 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow10, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2471 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2477 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow11_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17339 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow11, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2477 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((191 / 225) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow12_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((1337 / 1350) : ℝ) := by
      norm_num [AffineDual.value, outerLow12, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((191 / 225) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2489 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow13_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17423 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow13, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2489 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((499 / 585) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow14_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3493 / 3510) : ℝ) := by
      norm_num [AffineDual.value, outerLow14, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((499 / 585) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2501 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow15_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17507 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow15, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2501 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2507 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow16_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((17549 / 17550) : ℝ) := by
      norm_num [AffineDual.value, outerLow16, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2507 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2513 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow17_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((95494 / 96525) : ℝ) := by
      norm_num [AffineDual.value, outerLow17, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2513 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((2519 / 2925) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow18_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((55418 / 55575) : ℝ) := by
      norm_num [AffineDual.value, outerLow18, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((2519 / 2925) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((101 / 117) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 15 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerLow19_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3838 / 3861) : ℝ) := by
      norm_num [AffineDual.value, outerLow19, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
theorem outerHigh_strip {β : ℝ} {z : ℕ → ℝ}
    (hlo : (1 : ℝ) ≤ β) (hhi : β ≤ ((37 / 36) : ℝ))
    (p : QuarterWindowFamily β z) : fourQuarterLayers z ≤ 1 := by
  obtain ⟨i, ha, hb⟩ := outerCovers (1 : ℝ) ((37 / 36) : ℝ) β hlo hhi
  fin_cases i
  · have ha' : (1 : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((721 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh00_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((229 / 234) : ℝ) := by
      norm_num [AffineDual.value, outerHigh00, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((721 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((361 / 360) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh01_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((22631 / 23040) : ℝ) := by
      norm_num [AffineDual.value, outerHigh01, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((361 / 360) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((241 / 240) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh02_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((1829 / 1872) : ℝ) := by
      norm_num [AffineDual.value, outerHigh02, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((241 / 240) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((181 / 180) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh03_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3655 / 3744) : ℝ) := by
      norm_num [AffineDual.value, outerHigh03, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((181 / 180) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((145 / 144) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh04_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((913 / 936) : ℝ) := by
      norm_num [AffineDual.value, outerHigh04, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((145 / 144) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((121 / 120) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh05_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((4255 / 4368) : ℝ) := by
      norm_num [AffineDual.value, outerHigh05, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((121 / 120) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((727 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh06_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((39763 / 40320) : ℝ) := by
      norm_num [AffineDual.value, outerHigh06, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((727 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((91 / 90) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh07_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((79327 / 80640) : ℝ) := by
      norm_num [AffineDual.value, outerHigh07, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((91 / 90) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((81 / 80) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh08_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((157 / 160) : ℝ) := by
      norm_num [AffineDual.value, outerHigh08, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((81 / 80) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((73 / 72) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh09_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((6551 / 6720) : ℝ) := by
      norm_num [AffineDual.value, outerHigh09, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((73 / 72) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((731 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh10_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((7229 / 7488) : ℝ) := by
      norm_num [AffineDual.value, outerHigh10, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((731 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((61 / 60) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh11_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((2183 / 2240) : ℝ) := by
      norm_num [AffineDual.value, outerHigh11, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((61 / 60) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((733 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh12_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((2251 / 2400) : ℝ) := by
      norm_num [AffineDual.value, outerHigh12, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((733 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((367 / 360) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh13_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((9001 / 9600) : ℝ) := by
      norm_num [AffineDual.value, outerHigh13, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((367 / 360) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((49 / 48) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh14_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((10099 / 10800) : ℝ) := by
      norm_num [AffineDual.value, outerHigh14, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((49 / 48) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((46 / 45) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh15_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((4039 / 4320) : ℝ) := by
      norm_num [AffineDual.value, outerHigh15, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((46 / 45) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((737 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh16_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((631 / 675) : ℝ) := by
      norm_num [AffineDual.value, outerHigh16, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((737 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((41 / 40) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh17_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((20189 / 21600) : ℝ) := by
      norm_num [AffineDual.value, outerHigh17, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((41 / 40) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((739 / 720) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh18_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((3361 / 3600) : ℝ) := by
      norm_num [AffineDual.value, outerHigh18, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
  · have ha' : ((739 / 720) : ℝ) ≤ β := by
      norm_num [outerCut] at ha ⊢
      exact ha
    have hb' : β ≤ ((37 / 36) : ℝ) := by
      norm_num [outerCut] at hb ⊢
      exact hb
    have pc := windowFamily_at 13 p (by linarith only [ha']) (by
      norm_num <;> linarith only [hb'])
    have cert := outerHigh19_profileBound ha' hb' pc
    have h : fourQuarterLayers z ≤ ((6691 / 7200) : ℝ) := by
      norm_num [AffineDual.value, outerHigh19, Fin.sum_univ_succ, fourQuarterLayers] at cert ⊢
      linarith! only [cert]
    exact h.trans (by norm_num)
end JSP000299.Certificates
