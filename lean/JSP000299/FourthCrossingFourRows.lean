import JSP000299.FourthCrossingArbitraryBands

namespace JSP000299.FourthCrossing
open Certificates

theorem four_first_three17 (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hAlo : 132/125≤A) (hAhi : 4*A≤capR) :
    F capR≤17*A/20+F (capR-3*A) := by
  let C := capR
  let R := aperyMass F A
  have hc : C=23/5 := rfl
  have hn : targetR=12 := rfl
  have H1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-A)
    (by linarith only [hc]) (by linarith only [hc,hAhi]) (by norm_num; linarith only [hc,hn,hAlo])
  have H2 := apery_two_threshold_row F hT 2 2 (C:=C-A) (D:=C-2*A)
    (by linarith only [hc,hAhi]) (by linarith only [hc,hAhi]) (by norm_num; linarith only [hc,hn,hAlo])
  have H3 := apery_two_threshold_row F hT 0 5 (C:=C-A) (D:=C-2*A)
    (by linarith only [hc,hAhi]) (by linarith only [hc,hAhi]) (by norm_num; linarith only [hc,hn,hAlo])
  norm_num at H1 H2 H3
  have HS : R C+R (C-A)+R (C-2*A)=F C-F (C-3*A) := by
    dsimp only [R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring]
    ring
  change 2*R C+R (C-A)≤A at H1
  change 2*R (C-A)+2*R (C-2*A)≤A at H2
  change 5*R (C-2*A)≤A at H3
  change F C≤17*A/20+F (C-3*A)
  linarith only [H1,H2,H3,HS]

theorem four_first_three9 (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hAlo : 16/15≤A) (hAhi : 2*A≤capR) :
    F capR≤9*A/11+F (capR-3*A) := by
  let C := capR
  let R := aperyMass F A
  have hc : C=23/5 := rfl
  have hn : targetR=12 := rfl
  have h0 : 0≤C := by norm_num [hc]
  have h1 : 0≤C-A := by linarith only [hc,hAhi]
  have h2 : 2*A≤C := hAhi
  have H1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-A)
    h0 h1 (by norm_num; linarith only [hc,hn,hAlo])
  have H2 := real_apery_row_bound F hT [(1,C),(1,C-A),(2,C-2*A)]
    (by simp; exact ⟨h0,sub_nonneg.mp h1,h2⟩)
    (by norm_num; linarith only [hc,hn,hAlo])
  have H3 := apery_two_threshold_row F hT 3 1 (C:=C-A) (D:=C-2*A)
    h1 (sub_nonneg.mpr h2) (by norm_num; linarith only [hc,hn,hAlo])
  norm_num at H1 H2 H3
  change 2*R C+R (C-A)≤A at H1
  change R C+(R (C-A)+2*R (C-2*A))≤A at H2
  change 3*R (C-A)+R (C-2*A)≤A at H3
  have HS : R C+R (C-A)+R (C-2*A)=F C-F (C-3*A) := by
    dsimp only [R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring]
    ring
  change F C≤9*A/11+F (C-3*A)
  linarith only [H1,H2,H3,HS]

end JSP000299.FourthCrossing
