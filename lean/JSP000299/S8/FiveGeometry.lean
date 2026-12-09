import JSP000299.S8.FourFiveLow

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def fiveW (A : ℝ) : ℝ := 1-7*A/6

noncomputable def fiveSpanLo (A : ℝ) (k : ℕ) : ℝ :=
  max ((k:ℝ)*fiveW A) ((10-12*A+(k:ℝ)*((k:ℝ)+1)*fiveW A)/(2*(k:ℝ)))

noncomputable def fiveSpanHi (A : ℝ) (k : ℕ) : ℝ :=
  min (capR-5*A) ((10-11*A-(k:ℝ)*((k:ℝ)+1)*fiveW A)/(11-2*(k:ℝ)))

theorem five_high_profile_geometry {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hA0 : 32/39≤A) (hA1 : A≤59/70) (hW : fiveW A<F (capR-4*A)) :
    q.g=1 ∧ (q.k=1 ∨ q.k=2) ∧
    (q.k=1 → 75/91≤A ∧ A≤135/161) ∧ (q.k=2 → A≤93/112) ∧
    fiveSpanLo A q.k≤q.B-A ∧ q.B-A≤fiveSpanHi A q.k := by
  let w := F (capR-4*A)
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  have HW : 1-7*A/6<w := hW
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
  · have H11 := q.fold 11 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    have H12 := q.fold 12 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at hS H11 H12
    have HA : A≤135/161 := by linarith only [hS,hB,HW,hc]
    have H11' := H11.resolve_left (by push_neg; linarith only [hB,HW,HA,hc,hnR])
    have H12' := H12.resolve_right (by push_neg; linarith only [hS,HW,HA,hnR])
    have HA' : 75/91≤A := by linarith only [H12',hB,HW,hc,hnR]
    refine ⟨hg,.inl hk,fun _=>⟨HA',HA⟩,fun H=>by omega,?_,?_⟩
    · rw [hk]
      unfold fiveSpanLo fiveW
      norm_num only [Nat.cast_one,Nat.cast_ofNat]
      apply max_le <;> linarith only [H12',hS,HW,hnR]
    · rw [hk]
      unfold fiveSpanHi fiveW
      norm_num only [Nat.cast_one,Nat.cast_ofNat]
      apply le_min <;> linarith only [H11',hB,HW,hnR]
  · have H11 := q.fold 11 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    have H12 := q.fold 12 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at hS H11 H12
    have HA : A≤93/112 := by linarith only [hS,hB,HW,hc]
    have H11' := H11.resolve_left (by push_neg; linarith only [hB,HW,hA0,hc,hnR])
    have H12' := H12.resolve_right (by push_neg; linarith only [hS,HW,HA,hnR])
    refine ⟨hg,.inr hk,fun H=>by omega,fun _=>HA,?_,?_⟩
    · rw [hk]
      unfold fiveSpanLo fiveW
      norm_num only [Nat.cast_one,Nat.cast_ofNat]
      apply max_le <;> linarith only [H12',hS,HW,hnR]
    · rw [hk]
      unfold fiveSpanHi fiveW
      norm_num only [Nat.cast_one,Nat.cast_ofNat]
      apply le_min <;> linarith only [H11',hB,HW,hnR]
  · have H12 := q.fold 12 (by rw [hk]; decide) (by rw [hg]; decide) (by norm_num [hnR])
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at hS H12
    have HA : A≤93/112 := by linarith only [hS,hB,HW,hc]
    rcases H12 with H|H <;> linarith only [H,hS,hB,HW,HA,hc,hnR]
  · exfalso
    norm_num [hg,hk] at Hrank

end JSP000299.S8
