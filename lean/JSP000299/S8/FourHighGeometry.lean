import JSP000299.S8.FourFiveLow

open Filter Topology
namespace JSP000299.S8
open Certificates

theorem four_high_first (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hA0 : 251/252≤A) (hA1 : A≤59/56) :
    F capR≤9*A/10+F (capR-3*A) := by
  let C := capR
  let R := aperyMass F A
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have H1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-2*A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H2 := apery_two_threshold_row F hT 1 2 (C:=C) (D:=C-A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H3 := apery_two_threshold_row F hT 1 3 (C:=C) (D:=C-2*A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  norm_num at H1 H2 H3
  change 2*R C+R (C-2*A)≤A at H1
  change R C+2*R (C-A)≤A at H2
  change R C+3*R (C-2*A)≤A at H3
  have HS : R C+R (C-A)+R (C-2*A)=F C-F (C-3*A) := by
    dsimp only [R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring]
    ring
  change F C≤9*A/10+F (C-3*A)
  linarith only [H1,H2,H3,HS]

/-- After excluding rank-two progressions and rank-one even minima,
this is the exact alternative geometric package needed for high L=4. -/
theorem four_high_profile_geometry {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hA0 : 251/252≤A) (hA1 : A≤59/56) (hW : 1-9*A/10<F (capR-3*A)) :
    (q.g=1 ∧ q.k=1 ∧ A≤225/217 ∧ q.B≤8/7-A/35 ∧ q.offset≤(2/7)*(1-9*A/10)) ∨
    (q.g=2 ∧ q.k=1 ∧ A≤155/154 ∧ (∀ᶠ i in atTop,¬2∣q.a i)) := by
  let w := F (capR-3*A)
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have HW : 1-9*A/10<w := hW
  have hw0 : 0<w := by linarith only [hA1,HW]
  have hB := q.max_cap
  have hS := q.span
  change (q.g:ℝ)*(q.k:ℝ)*w≤q.B-A at hS
  have Hrank : q.g*q.k<3 := by
    by_contra! H
    have Hr : (3:ℝ)≤(q.g:ℝ)*(q.k:ℝ) := by exact_mod_cast H
    linarith only [hS,hB,HW,hA0,hc,mul_le_mul_of_nonneg_right Hr hw0.le]
  have hga := Nat.le_mul_of_pos_right q.g q.rankPos
  have hka := Nat.le_mul_of_pos_left q.k q.stepPos
  have hG : q.g=1 ∨ q.g=2 := by have h := q.stepPos; omega
  have hK : q.k=1 ∨ q.k=2 := by have h := q.rankPos; omega
  rcases hG with hg|hg <;> rcases hK with hk|hk
  · left
    have H9 := q.fold 9 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at hS H9
    change _≤capR-3*A at hB
    have HA : A≤225/217 := by linarith only [hS,hB,HW,hc]
    have H9' := H9.resolve_left (by push_neg; linarith only [hB,HW,HA,hc,hnR])
    have Hd : q.offset=2*(q.B-A)-2*w := by norm_num [NormalizedEarlyProfile.offset,hg,hk,w]
    refine ⟨hg,hk,HA,?_,?_⟩ <;> linarith only [H9',Hd,HW,hnR]
  · have H9 := q.fold 9 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at hS H9
    rcases H9 with H|H <;> linarith only [H,hS,hB,HW,hA0,hnR,hc]
  · right
    norm_num [hg,hk] at hS
    have HA : A≤155/154 := by linarith only [hS,hB,HW,hc]
    refine ⟨hg,hk,HA,?_⟩
    have hs : ∀ᶠ i in atTop, LevProfileSection (q.S i) (q.P i) (q.a i) (q.b i) 2 1 := by
      simpa only [hg,hk] using q.source
    have H := lev_eventually_no_selected_residue_window (P:=q.P) q.a q.b q.n
      (fun _=>0) (fun _=>0) 9 0 2 1 (by decide) q.realized.scaleTop q.minLimit q.maxLimit
      (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
      (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds)
      q.targetLimit q.massLimit hs q.noTarget (by norm_num [hnR])
      (by norm_num; linarith only [hB,HW,HA,hc,hnR])
      (by norm_num; linarith only [hS,HW,HA,hnR])
    filter_upwards [H,q.divTarget 2 (by decide)] with i HH hn hi
    apply HH 0 le_rfl le_rfl (q.S i).zero_mem
    norm_num
    omega
  · exfalso
    norm_num [hg,hk] at Hrank

end JSP000299.S8
