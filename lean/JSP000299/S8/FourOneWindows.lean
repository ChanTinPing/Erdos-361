import JSP000299.S8.FourHighGeometry
import JSP000299.S8.ConstantWindowCover
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299.S8
open Certificates

theorem fourOne_closed_absent {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hg : q.g=1) (hk : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A))
    (hOffset : q.offset≤(2/7)*(1-9*A/10))
    (j t : ℕ) (hj : 2≤j) (ht : 0<t)
    {l u : ℝ} (hl : 0≤l) (hlu : l≤u)
    (hL : (10-(j:ℝ)*(1+A/10))/(t:ℝ)≤l)
    (hU : u≤(68/7+(9/35-(j:ℝ))*A)/(t:ℝ)) :
    F u=F l := by
  have hN : targetR=10 := rfl
  let w := F (capR-3*A)
  have hw : 1-9*A/10<w := hW
  have ds : q.offset=2*(q.B-A)-2*w := by
    norm_num [NormalizedEarlyProfile.offset,hg,hk,w]
  have Hspan := q.span
  norm_num [hg,hk] at Hspan
  change w≤q.B-A at Hspan
  have hoff0 : 0≤q.offset := by linarith only [Hspan,ds]
  have hJ : (2:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have hT : (0:ℝ)<(t:ℝ) := by exact_mod_cast ht
  have hR1 : (j:ℝ)*(A+w)≤(j:ℝ)*q.B-q.offset := by
    have H := mul_le_mul_of_nonneg_left Hspan (sub_nonneg.mpr hJ)
    nlinarith only [H,ds]
  have hR2 : (j:ℝ)*(1+A/10)<(j:ℝ)*(A+w) :=
    mul_lt_mul_of_pos_left (by linarith only [hw]) (by linarith only [hJ])
  apply profile_constant_of_no_selected_open q.realized hl hlu
  intro x hx hx'
  have Hlower := (div_le_iff₀ hT).mp hL
  have Hupper := (le_div_iff₀ hT).mp hU
  have HL := mul_lt_mul_of_pos_right hx hT
  have HU := mul_lt_mul_of_pos_right hx' hT
  have hleft : (t:ℝ)*x+(j:ℝ)*A+q.offset<targetR := by
    nlinarith only [HU,Hupper,hOffset,hN]
  have hJA : 0≤(j:ℝ)*A := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hA0])
  exact q.mixed_rankOne hg j t (by rwa [hk])
    (by linarith only [hleft,hJA,hoff0]) hleft (by linarith only [HL,Hlower,hR1,hR2,hN])

theorem fourOne_genuine_end_gap {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hB : q.B≤8/7-A/35) {l u : ℝ} (h₁ : 8/7-A/35≤l) (h₂ : l≤u) (h₃ : u≤capR-3*A) :
    F u=F l := by
  have hm := (realized_standard_prefix_bounds q.realized).1
  have H := hm (hB.trans h₁)
  rw [q.flat_max] at H
  exact le_antisymm ((hm h₃).trans H) (hm h₂)

end JSP000299.S8

namespace JSP000299.S8
open Certificates

noncomputable def fourTime (A : ℝ) (i : ℕ) : ℝ :=
  if i=4 then A else capR-(i:ℝ)*A

noncomputable def fourSlice (F : ℝ→ℝ) (A : ℝ) (i : ℕ) : ℝ :=
  F (fourTime A i)-F (fourTime A (i+1))

theorem four_slice_as_apery (F : ℝ→ℝ) (A : ℝ) (i : ℕ) (hi : i<4)
    (hz : ∀ t≤A,F t=0) (hA : 251/252≤A) :
    fourSlice F A i=aperyMass F A (capR-(i:ℝ)*A) := by
  have h0 : ¬i=4 := by omega
  unfold fourSlice fourTime aperyMass
  rw [if_neg h0]
  by_cases h : i+1=4
  · have H : i=3 := by omega
    subst i
    rw [if_pos h,hz A le_rfl]
    have HZ : F (capR-(3:ℕ)*A-A)=0 := hz _ (by norm_num [capR]; linarith only [hA])
    rw [HZ]
  · rw [if_neg h,Nat.cast_succ]
    rw [show capR-((i:ℝ)+1)*A=capR-(i:ℝ)*A-A by ring]

theorem four_slice_row (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (hA : 251/252≤A) (hz : ∀ t≤A,F t=0) (r : List (ℕ×ℕ))
    (hi : ∀ x∈r,x.2<4)
    (hp : ∀ x∈r,0≤capR-(x.2:ℝ)*A)
    (hB : (r.map (fun x => (x.1:ℝ)*(capR-(x.2:ℝ)*A))).sum≤targetR+A) :
    (r.map (fun x => (x.1:ℝ)*fourSlice F A x.2)).sum≤A := by
  have H := real_apery_row_bound F ht (r.map (fun x => (x.1,capR-(x.2:ℝ)*A)))
    (by intro x hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact hp s hs)
    (by simpa only [List.map_map,Function.comp_def] using hB)
  simp only [List.map_map,Function.comp_def] at H
  convert H using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [four_slice_as_apery F A x.2 (hi x hx) hz hA]

theorem four_slice_sum (F : ℝ→ℝ) (A : ℝ) (hz : ∀ t≤A,F t=0) :
    fourSlice F A 0+fourSlice F A 1+fourSlice F A 2+fourSlice F A 3=F capR := by
  unfold fourSlice
  have H : fourTime A 0=capR := by simp [fourTime]
  rw [H,show fourTime A 4=A by simp [fourTime],hz A le_rfl]
  ring_nf

theorem four_slice_three_endpoint {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hz : ∀ t≤A,F t=0) (hA : 251/252≤A) (hA1 : A≤59/56) :
    fourSlice F A 3≤10/9-A := by
  have H := repeated_fixedWindow_endpoint_bound q.realized q.n 9 (by decide)
    (U:=A) (V:=capR-3*A) (by linarith only [hA]) (by norm_num [capR]; linarith only [hA1])
    q.noTarget q.targetLimit
  change 9*(F (capR-3*A)-F A)≤ max (targetR-9*A) (9*(capR-3*A)-targetR) at H
  rw [max_eq_left (by norm_num [targetR,capR]; linarith only [hA])] at H
  unfold fourSlice
  rw [show fourTime A 3=capR-3*A by norm_num [fourTime],
    show fourTime A 4=A by simp [fourTime]]
  norm_num [targetR] at H
  linarith only [H]

theorem four_slice_one_span {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hA : A≤59/56) : fourSlice F A 3+4*A≤capR := by
  have hu := (realized_standard_prefix_bounds q.realized).2.2
  have H := hu A (capR-3*A) (by norm_num [capR]; linarith only [hA])
  unfold fourSlice
  rw [show fourTime A 3=capR-3*A by norm_num [fourTime],
    show fourTime A 4=A by simp [fourTime]]
  linarith only [H]

end JSP000299.S8
