import JSP000299.ThirdCrossingRows

namespace JSP000299.ThirdCrossing

/-- The exact analytic capacity of the one-layer residue obstruction.
Middle endpoint bounds and large-index Kneser together leave a strict
margin of 1/3780 in physical scaled units. -/
theorem no_outer_lift_large_index {A D w v : ℝ} {d : ℕ}
    (hbad : 1<w) (h3 : 3*w≤A) (h4 : 4*A+6*w≤targetR)
    (h5 : targetR≤5*A+4*D-6*w) (hD : 2*w≤D)
    (hB : A+D≤capR) (hd : 35≤d)
    (hE3 : let r := targetR-5*A
      v≤max (r/3-(r-D)) ((r+A-2*D)-r/3))
    (hE4 : let r := targetR-5*A
      v≤max (r/4-(r-D)) ((r+A-2*D)-r/4))
    (hK : 3*w≤D+v+D/(d:ℝ)) : False := by
  let r := targetR-5*A
  let a3 := 2*D-2*r/3
  let a4 := 2*D-3*r/4
  let b3 := A+2*r/3-D
  let b4 := A+3*r/4-D
  have hT : targetR=55/3 := rfl
  have hC : capR=67/12 := rfl
  have hR : r=targetR-5*A := rfl
  have hD' : D≤31/12 := by linarith only [hB,hC,h3,hbad]
  have h4' : a4≤79/27 := by dsimp only [a4]; linarith only [hR,hT,hC,hB,h4,hbad]
  have h3' : b3≤79/27 := by dsimp only [b3]; linarith only [hR,hT,h5,h3,hbad]
  have havg : a3/3+2*b4/3≤79/27 := by
    dsimp only [a3,b4]
    linarith only [hR,hT,h3,hbad]
  have hm : D+v≤79/27 := by
    by_contra! hx
    have H3 : D+v≤max a3 b3 := by
      dsimp only at hE3
      change v≤max (r/3-(r-D)) ((r+A-2*D)-r/3) at hE3
      have hL : D+(r/3-(r-D))=a3 := by dsimp only [a3]; ring
      have hR : D+((r+A-2*D)-r/3)=b3 := by dsimp only [b3]; ring
      rw [←hL,←hR,←add_max]
      exact add_le_add (le_refl D) hE3
    have H4 : D+v≤max a4 b4 := by
      dsimp only at hE4
      change v≤max (r/4-(r-D)) ((r+A-2*D)-r/4) at hE4
      have hL : D+(r/4-(r-D))=a4 := by dsimp only [a4]; ring
      have hR : D+((r+A-2*D)-r/4)=b4 := by dsimp only [b4]; ring
      rw [←hL,←hR,←add_max]
      exact add_le_add (le_refl D) hE4
    have ha3 : 79/27<a3 := by
      by_contra! h
      exact not_le_of_gt hx (H3.trans (max_le h h3'))
    have hb4 : 79/27<b4 := by
      by_contra! h
      exact not_le_of_gt hx (H4.trans (max_le h4' h))
    linarith only [havg,ha3,hb4]
  have hDR : (35:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hd0 : (0:ℝ)<(d:ℝ) := by linarith
  have H : D/(d:ℝ)≤31/420 := by
    apply (div_le_iff₀ hd0).2
    linarith only [hD',hDR]
  linarith only [hm,H,hK,hbad]

end JSP000299.ThirdCrossing
