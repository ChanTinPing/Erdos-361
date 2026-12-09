import JSP000299.S8.FourHighGeometry
import JSP000299.ParitySelectedWindows

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def physicalCut (r : ℕ→ℝ) (x : ℝ) (i : ℕ) : ℕ := ⌊x*r i⌋₊

def ExcludedParityWindow (S : ℕ→AddSubmonoid ℕ) (r : ℕ→ℝ) (p : ℕ) (u v : ℝ) : Prop :=
  ∀ᶠ i in atTop,∀ x,physicalCut r u i≤x→x≤physicalCut r v i→x∈S i→x%2=p→False

theorem ExcludedParityWindow.join {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {p : ℕ} {u v w : ℝ}
    (h₁ : ExcludedParityWindow S r p u v) (h₂ : ExcludedParityWindow S r p v w) :
    ExcludedParityWindow S r p u w := by
  filter_upwards [h₁,h₂] with i ha hb
  intro x hx hy hg hp
  by_cases H : x≤physicalCut r v i
  · exact ha x hx H hg hp
  · exact hb x (le_of_not_ge H) hy hg hp

theorem fourTwo_closed_absent {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hg : q.g=2) (hk : q.k=1) (hA0 : 251/252≤A)
    (hao : ∀ᶠ i in atTop,¬2∣q.a i)
    (hW : 1-9*A/10<F (capR-3*A))
    (p k j : ℕ) (hk' : 2≤k) (hj : 0<j)
    (hpar : ∀ x a : ℕ,x%2=p→¬2∣a→2∣j*x+k*a)
    {l u : ℝ} (hlu : 0≤l) (hu : 0≤u)
    (hJL : (10-(k:ℝ)*(2-4*A/5))/(j:ℝ)<l)
    (hJU : u<(14-2*capR+(22/5-(k:ℝ))*A)/(j:ℝ))
    (hJ : (j:ℝ)*u<targetR) :
    ExcludedParityWindow q.S q.r p l u := by
  let w := F (capR-3*A)
  have hnR : targetR=10 := rfl
  have hw : 1-9*A/10<w := hW
  have hS := q.span
  norm_num [hg,hk] at hS
  change 2*w≤q.B-A at hS
  have hB := q.max_cap
  have hOff : 2*(q.B-A)-4*w≤2*capR-4-22*A/5 := by linarith only [hB,hw]
  have hK : (2:ℝ)≤(k:ℝ) := by exact_mod_cast hk'
  have hApos : (0:ℝ)<(j:ℝ) := by exact_mod_cast hj
  have H₁ := (div_lt_iff₀ hApos).mp hJL
  have H₂ := (lt_div_iff₀ hApos).mp hJU
  have Hright : (k:ℝ)*(A+2*w)≤(k:ℝ)*q.B-(2*(q.B-A)-4*w) := by
    have H := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hK)
    nlinarith only [H]
  have Hright' : (k:ℝ)*(2-4*A/5)<(k:ℝ)*(A+2*w) :=
    mul_lt_mul_of_pos_left (by linarith only [hw]) (by linarith only [hK])
  have hsrc : ∀ᶠ i in atTop,LevProfileSection (q.S i) (q.P i) (q.a i) (q.b i) 2 1 := by
    simpa only [hg,hk] using q.source
  have HI := lev_eventually_no_selected_residue_window (P:=q.P) q.a q.b q.n
    (physicalCut q.r l) (physicalCut q.r u) k j 2 1 hk' q.realized.scaleTop q.minLimit q.maxLimit
    (tendsto_floor_mul_div q.r q.realized.scaleTop l hlu)
    (tendsto_floor_mul_div q.r q.realized.scaleTop u hu)
    q.targetLimit q.massLimit hsrc q.noTarget hJ
    (by norm_num; nlinarith only [hOff,H₂,hnR])
    (by norm_num; linarith only [H₁,Hright,Hright',hnR])
  filter_upwards [HI,hao,q.divTarget 2 (by decide)] with i hi hao' hn
  intro x hx hy hxs hxpar
  apply hi x hx hy hxs
  norm_num
  have H : (2:ℤ)∣(j:ℤ)*x+(k:ℤ)*q.a i := by exact_mod_cast hpar x (q.a i) hxpar hao'
  have HN : (2:ℤ)∣(q.n i:ℤ) := by exact_mod_cast hn
  simpa only [sub_sub] using dvd_sub HN H

end JSP000299.S8
