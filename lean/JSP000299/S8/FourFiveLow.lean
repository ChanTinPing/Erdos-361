import JSP000299.S8.EarlyWindow

open Filter Topology
namespace JSP000299.S8
open Certificates

/-- Genuine bounded window arithmetic after short mass rows. -/
theorem five_first_four (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hA0 : 123/154≤A) (hA1 : A≤59/70) :
    F capR≤7*A/6+F (capR-4*A) := by
  let C := capR
  let R := aperyMass F A
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have H1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-3*A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H2 := apery_two_threshold_row F hT 3 0 (C:=C-A) (D:=C-A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H3 := apery_two_threshold_row F hT 4 0 (C:=C-2*A) (D:=C-2*A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H4 := apery_two_threshold_row F hT 2 3 (C:=C-2*A) (D:=C-3*A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  norm_num at H1 H2 H3 H4
  change 2*R C+R (C-3*A)≤A at H1
  change 3*R (C-A)≤A at H2
  change 4*R (C-2*A)≤A at H3
  change 2*R (C-2*A)+3*R (C-3*A)≤A at H4
  have HS : R C+R (C-A)+R (C-2*A)+R (C-3*A)=F C-F (C-4*A) := by
    dsimp only [R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring,
      show C-3*A-A=C-4*A by ring]
    ring
  change F C≤7*A/6+F (C-4*A)
  linarith only [H1,H2,H3,H4,HS]

theorem four_low_first (F : ℝ→ℝ) (A : ℝ) (hT : TrueAperyModulus F targetR A)
    (hA0 : 107/112≤A) (hA1 : A≤48/49) (hz : ∀ t≤A,F t=0) :
    16*F capR≤15*A+13*F (capR-3*A) := by
  let C := capR
  let R := aperyMass F A
  have hc : C=59/14 := rfl
  have hn : targetR=10 := rfl
  have H1 := apery_two_threshold_row F hT 2 1 (C:=C) (D:=C-2*A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H2 := apery_two_threshold_row F hT 1 2 (C:=C) (D:=C-A)
    (by linarith only [hc]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  have H3 := apery_two_threshold_row F hT 4 1 (C:=C-2*A) (D:=C-3*A)
    (by linarith only [hc,hA1]) (by linarith only [hc,hA1]) (by norm_num; linarith only [hc,hn,hA0])
  norm_num at H1 H2 H3
  change 2*R C+R (C-2*A)≤A at H1
  change R C+2*R (C-A)≤A at H2
  change 4*R (C-2*A)+R (C-3*A)≤A at H3
  have HT := hz (C-4*A) (by linarith only [hc,hA0])
  have hrw : R (C-3*A)=F (C-3*A) := by
    unfold R aperyMass
    rw [show C-3*A-A=C-4*A by ring,HT,sub_zero]
  rw [hrw] at H3
  have HS : R C+R (C-A)+R (C-2*A)=F C-F (C-3*A) := by
    dsimp only [R,aperyMass]
    rw [show C-A-A=C-2*A by ring,show C-2*A-A=C-3*A by ring]
    ring
  change 16*F C≤15*A+13*F (C-3*A)
  linarith only [H1,H2,H3,HS]

theorem rank_types_below_four {g k : ℕ} {w B A : ℝ}
    (hg : 0<g) (hk : 0<k) (hw : 0<w) (hs : (g:ℝ)*(k:ℝ)*w≤B-A) (h4 : B-A<4*w) :
    (g=1∧k=1) ∨ (g=1∧k=2) ∨ (g=1∧k=3) ∨ (g=2∧k=1) ∨ (g=3∧k=1) := by
  have hprod : g*k<4 := by
    by_contra! H
    have HR : (4:ℝ)≤(g:ℝ)*(k:ℝ) := by exact_mod_cast H
    linarith only [hs,h4,mul_le_mul_of_nonneg_right HR hw.le]
  have h1 := Nat.le_mul_of_pos_right g hk
  have h2 := Nat.le_mul_of_pos_left k hg
  have h3 : g≤3 := by omega
  have h4' : k≤3 := by omega
  interval_cases g <;> interval_cases k <;> norm_num at *

theorem four_low_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hA0 : 107/112≤A) (hA1 : A≤48/49) : F capR≤1 := by
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  let V := capR-3*A
  let w := F V
  have hv : V=capR-3*A := rfl
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  by_contra! hb
  have H := four_low_first F A hT hA0 hA1 hz
  change 16*F capR≤15*A+13*w at H
  have hW : (16-15*A)/13<w := by linarith only [H,hb]
  have hw : 0<w := by linarith only [hW,hA1]
  have hAV : A<V := by linarith only [hv,hc,hA1]
  have hF : F A<F V := by rw [hz A le_rfl]; exact hw
  obtain ⟨q⟩ := normalizedEarlyProfile_of_realized p n a hn hd ha hN hA hT.positive hAV hF
  have hB := q.max_cap
  have hS := q.span
  have ht := rank_types_below_four q.stepPos q.rankPos hw hS
    (by linarith only [hW,hA0,hA1,hB,hv,hc])
  have hf (m : ℕ) (hm : 2*q.k≤m) (hdiv : q.g∣m) := q.fold m hm hdiv (by norm_num [hnR])
  rcases ht with ⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩
  · have h9 := hf 9 (by rw [hk]; decide) (by rw [hg]; decide)
    have h10 := hf 10 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at h9 h10 hS
    have H := h10.resolve_right (by push_neg; linarith only [hS,hW,hA1,hnR])
    rcases h9 with H'|H' <;> linarith only [H',H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have h9 := hf 9 (by rw [hk]; decide) (by rw [hg]; decide)
    have h10 := hf 10 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at h9 h10 hS
    have H := h10.resolve_right (by push_neg; linarith only [hS,hW,hA1,hnR])
    rcases h9 with H'|H' <;> linarith only [H',H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have h9 := hf 9 (by rw [hk]; decide) (by rw [hg]; decide)
    have h10 := hf 10 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at h9 h10 hS
    have H := h10.resolve_right (by push_neg; linarith only [hS,hW,hA1,hnR])
    rcases h9 with H'|H' <;> linarith only [H',H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have H := hf 10 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at H hS
    rcases H with H|H <;> linarith only [H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have H := hf 9 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at H hS
    rcases H with H|H <;> linarith only [H,hB,hv,hc,hS,hW,hA0,hA1,hnR]

theorem five_low_score
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n a : ℕ→ℕ) (A : ℝ) (hn : ∀ᶠ i in atTop,n i∉S i)
    (hd : ∀ d : ℕ,0<d→∀ᶠ i in atTop,d∣n i)
    (ha : ∀ᶠ i in atTop,0<a i∧a i∈S i∧∀ x∈S i,0<x→a i≤x)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hA : Tendsto (fun i => (a i:ℝ)/r i) atTop (𝓝 A))
    (hT : TrueAperyModulus F targetR A)
    (hA0 : 123/154≤A) (hA1 : A≤32/39) : F capR≤1 := by
  have hc : capR=59/14 := rfl
  have hnR : targetR=10 := rfl
  let V := capR-4*A
  let w := F V
  have hv : V=capR-4*A := rfl
  have hz := realized_prefix_vanish_to_least p a (ha.mono (fun _ H x hx hp=>H.2.2 x hx hp)) hA
  by_contra! hb
  have H := five_first_four F A hT hA0 (by linarith only [hA1])
  change F capR≤7*A/6+w at H
  have hW : 1-7*A/6<w := by linarith only [H,hb]
  have hw : 0<w := by linarith only [hW,hA1]
  have hAV : A<V := by linarith only [hv,hc,hA1]
  have hF : F A<F V := by rw [hz A le_rfl]; exact hw
  obtain ⟨q⟩ := normalizedEarlyProfile_of_realized p n a hn hd ha hN hA hT.positive hAV hF
  have hB := q.max_cap
  have hS := q.span
  have ht := rank_types_below_four q.stepPos q.rankPos hw hS
    (by linarith only [hW,hA0,hA1,hB,hv,hc])
  have hf (m : ℕ) (hm : 2*q.k≤m) (hdiv : q.g∣m) := q.fold m hm hdiv (by norm_num [hnR])
  rcases ht with ⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩|⟨hg,hk⟩
  · have H := hf 12 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at H hS
    rcases H with H|H <;> linarith only [H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have h11 := hf 11 (by rw [hk]; decide) (by rw [hg]; decide)
    have h12 := hf 12 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at h11 h12 hS
    have H := h12.resolve_right (by push_neg; linarith only [hS,hW,hA1,hnR])
    rcases h11 with H'|H' <;> linarith only [H',H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have h11 := hf 11 (by rw [hk]; decide) (by rw [hg]; decide)
    have h12 := hf 12 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at h11 h12 hS
    have H := h12.resolve_right (by push_neg; linarith only [hS,hW,hA1,hnR])
    rcases h11 with H'|H' <;> linarith only [H',H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have H := hf 12 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at H hS
    rcases H with H|H <;> linarith only [H,hB,hv,hc,hS,hW,hA0,hA1,hnR]
  · have H := hf 12 (by rw [hk]; decide) (by rw [hg]; decide)
    norm_num [hg,hk,NormalizedEarlyProfile.offset] at H hS
    rcases H with H|H <;> linarith only [H,hB,hv,hc,hS,hW,hA0,hA1,hnR]

end JSP000299.S8
