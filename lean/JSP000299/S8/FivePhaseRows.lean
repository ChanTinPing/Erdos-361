import JSP000299.S8.FiveGeometry
import JSP000299.S8.AperyBinaryGrowth
import JSP000299.S8.ConstantWindowCover

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def fiveTime (A : ℝ) (i : ℕ) : ℝ := capR-(i:ℝ)*A/4
noncomputable def fiveZ (F : ℝ→ℝ) (A : ℝ) (i : ℕ) : ℝ := aperyMass F A (fiveTime A i)

theorem fiveZ_delta (F : ℝ→ℝ) (A : ℝ) (i : ℕ) :
    fiveZ F A i=F (fiveTime A i)-F (fiveTime A (i+4)) := by
  unfold fiveZ aperyMass
  rw [show fiveTime A i-A=fiveTime A (i+4) by unfold fiveTime; push_cast; ring]

theorem five_time_zero {F : ℝ→ℝ} {A : ℝ} (hz : ∀ t≤A,F t=0)
    (hA : 32/39≤A) (i : ℕ) (hi : 17 ≤ i) : F (fiveTime A i)=0 := by
  apply hz
  have hI : (17:ℝ)≤(i:ℝ) := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right hI (show 0≤A by linarith only [hA])
  unfold fiveTime
  linarith only [hh,hA,show capR=59/14 from rfl]

theorem fiveZ_window (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (r : List (ℕ×ℕ)) (hp : ∀ x∈r,0≤fiveTime A x.2)
    (hB : (r.map (fun x => (x.1:ℝ)*fiveTime A x.2)).sum≤targetR+A) :
    (r.map (fun x => (x.1:ℝ)*fiveZ F A x.2)).sum≤A := by
  have H := real_apery_row_bound F ht (r.map (fun x => (x.1,fiveTime A x.2)))
    (by intro x hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact hp s hs)
    (by simpa only [List.map_map,Function.comp_def] using hB)
  simpa only [List.map_map,Function.comp_def,fiveZ] using H

theorem fiveZ_growth
    {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hA : 0<A) (i j k : ℕ) (h0 : 0≤fiveTime A i) (h1 : 0≤fiveTime A j)
    (hs : fiveTime A i+fiveTime A j≤fiveTime A k) (hN : fiveTime A k<targetR) :
    fiveZ F A i+fiveZ F A j≤fiveZ F A k :=
  realized_apery_binary_growth q.realized q.n q.a q.noTarget q.divTarget
    (by
      have ha := q.minLimit.eventually (lt_mem_nhds (show 0<A from hA))
      filter_upwards [ha] with i h
      by_contra! H
      rw [Nat.eq_zero_of_le_zero H,Nat.cast_zero,zero_div] at h
      exact (lt_irrefl 0) h)
    (q.source.mono (fun _ H=>H.included _ H.min_mem)) q.targetLimit q.minLimit h0 h1 hs hN

theorem fiveZ_one_span {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hz : ∀ t≤A,F t=0) (hA0 : 32/39≤A) (hA1 : A≤59/70) :
    fiveZ F A 16+5*A≤capR := by
  have hAV : A≤fiveTime A 16 := by norm_num [fiveTime,capR]; linarith only [hA1]
  have H := (realized_standard_prefix_bounds q.realized).2.2 A _ hAV
  rw [hz A le_rfl,sub_zero] at H
  rw [fiveZ_delta,five_time_zero hz hA0 (16+4) (by decide),sub_zero]
  norm_num [fiveTime] at H ⊢
  linarith only [H]

theorem fiveZ_objective {F : ℝ→ℝ} {A : ℝ} (hz : ∀ t≤A,F t=0) (hA0 : 32/39≤A) :
    fiveZ F A 0+fiveZ F A 4+fiveZ F A 8+fiveZ F A 12+fiveZ F A 16=F capR := by
  simp only [fiveZ_delta]
  rw [show fiveTime A 0=capR by simp [fiveTime],
    five_time_zero hz hA0 20 (by decide)]
  ring_nf

end JSP000299.S8

namespace JSP000299.S8
open Certificates

theorem five_closed_absent {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (hg : q.g=1) (k : ℕ) (hk : q.k=k) (hK : 1≤k)
    (hA0 : 32/39≤A) (hA1 : A≤59/70) (hW : fiveW A<F (capR-4*A))
    (loSpan hiSpan : ℝ) (hSlo : loSpan≤q.B-A) (hShi : q.B-A≤hiSpan)
    (i j : ℕ) (hi : 2*k ≤ i) (hj : 0<j)
    {l u : ℝ} (hL0 : 0≤l) (hLU : l≤u)
    (hL : (10-(i:ℝ)*A-((i:ℝ)-2*(k:ℝ))*loSpan-(k:ℝ)*((k:ℝ)+1)*fiveW A)/(j:ℝ)≤l)
    (hU : u≤(10-(i:ℝ)*A-2*(k:ℝ)*hiSpan+(k:ℝ)*((k:ℝ)+1)*fiveW A)/(j:ℝ)) :
    F u=F l := by
  let w := F (capR-4*A)
  have hnR : targetR=10 := rfl
  have hWW : 1-7*A/6<w := hW
  have hw0 : 0<w := by linarith only [hWW,hA1]
  have hK0 : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hK
  have hI : 2*(k:ℝ)≤(i:ℝ) := by exact_mod_cast hi
  have hJ : (0:ℝ)<(j:ℝ) := by exact_mod_cast hj
  have hS := q.span
  simp only [hg,hk,Nat.cast_one,one_mul] at hS
  change (k:ℝ)*w≤q.B-A at hS
  have hDS : q.offset=(k:ℝ)*(2*(q.B-A)-((k:ℝ)+1)*w) := by simp [NormalizedEarlyProfile.offset,hg,hk,w]
  have hO0 : 0≤q.offset := by
    rw [hDS]
    apply mul_nonneg (by linarith only [hK0])
    have HH := mul_le_mul_of_nonneg_right (show (k:ℝ)+1≤2*(k:ℝ) by linarith only [hK0]) hw0.le
    linarith only [HH,hS]
  have hgrowthW := mul_le_mul_of_nonneg_left hW.le
    (show 0≤(k:ℝ)*((k:ℝ)+1) by positivity)
  have hO : q.offset≤2*(k:ℝ)*hiSpan-(k:ℝ)*((k:ℝ)+1)*fiveW A := by
    have H := mul_le_mul_of_nonneg_left hShi (show 0≤2*(k:ℝ) by positivity)
    nlinarith only [H,hgrowthW,hDS]
  have hRight : (i:ℝ)*A+((i:ℝ)-2*(k:ℝ))*loSpan+(k:ℝ)*((k:ℝ)+1)*fiveW A≤
      (i:ℝ)*q.B-q.offset := by
    have H := mul_le_mul_of_nonneg_left hSlo (sub_nonneg.mpr hI)
    nlinarith only [H,hgrowthW,hDS]
  apply profile_constant_of_no_selected_open q.realized hL0 hLU
  intro x hx hx'
  have hlower := (div_le_iff₀ hJ).mp hL
  have hupper := (le_div_iff₀ hJ).mp hU
  have HL := mul_lt_mul_of_pos_right hx hJ
  have HU := mul_lt_mul_of_pos_right hx' hJ
  have hleft : (j:ℝ)*x+(i:ℝ)*A+q.offset<targetR := by
    nlinarith only [HU,hupper,hO,hnR]
  have hIA : 0≤(i:ℝ)*A := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hA0])
  exact q.mixed_rankOne hg i j (by rwa [hk]) (by linarith only [hleft,hIA,hO0])
    hleft (by linarith only [HL,hlower,hRight,hnR])

theorem five_flat_above {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-4*A) (F (capR-4*A)))
    (B : ℝ) (hB : q.B-A≤B) {l u : ℝ} (h₁ : A+B≤l) (h₂ : l≤u) (h₃ : u≤capR-4*A) :
    F u=F l := by
  have hm := (realized_standard_prefix_bounds q.realized).1
  have HL := hm (show q.B≤l by linarith only [hB,h₁])
  rw [q.flat_max] at HL
  exact le_antisymm ((hm h₃).trans HL) (hm h₂)

end JSP000299.S8
