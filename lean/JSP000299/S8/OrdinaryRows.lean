import JSP000299.S8.Base
import JSP000299.RepeatedEndpointLimit

open Filter Topology
namespace JSP000299.S8
open Certificates

noncomputable def usualTime (A : ℝ) (i : ℕ) : ℝ := capR-(i:ℝ)*A
noncomputable def usualZ (F : ℝ→ℝ) (A : ℝ) (i : ℕ) : ℝ := aperyMass F A (usualTime A i)

theorem usualZ_delta (F : ℝ→ℝ) (A : ℝ) (i : ℕ) :
    usualZ F A i=F (usualTime A i)-F (usualTime A (i+1)) := by
  unfold usualZ aperyMass
  rw [show usualTime A i-A=usualTime A (i+1) by unfold usualTime; push_cast; ring]

theorem usualZ_window (F : ℝ→ℝ) (A : ℝ) (ht : TrueAperyModulus F targetR A)
    (r : List (ℕ×ℕ)) (hp : ∀ x∈r,0≤usualTime A x.2)
    (hB : (r.map (fun x => (x.1:ℝ)*usualTime A x.2)).sum≤targetR+A) :
    (r.map (fun x => (x.1:ℝ)*usualZ F A x.2)).sum≤A := by
  have H := real_apery_row_bound F ht (r.map (fun x => (x.1,usualTime A x.2)))
    (by intro x hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact hp s hs)
    (by simpa only [List.map_map,Function.comp_def] using hB)
  simpa only [List.map_map,Function.comp_def,usualZ] using H

theorem usualTail_span (F : ℝ→ℝ) (A : ℝ) (i : ℕ)
    (hz : ∀ t≤A,F t=0) (hu : ∀ s t : ℝ,s≤t→F t-F s≤t-s)
    (hA : ((i:ℝ)+1)*A≤capR) :
    F (usualTime A i)+((i:ℝ)+1)*A≤capR := by
  have H := hu A (usualTime A i) (by unfold usualTime; linarith only [hA])
  rw [hz A le_rfl,sub_zero] at H
  unfold usualTime at H ⊢
  linarith only [H]

theorem usualTail_endpoint
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} (p : RealizedPrefixLimit S r F)
    (n : ℕ→ℕ) (A : ℝ) (i k : ℕ) (hk : 2≤k)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hz : ∀ t≤A,F t=0) (hA0 : 0<A) (hA : ((i:ℝ)+1)*A≤capR) :
    (k:ℝ)*F (usualTime A i)≤
      max (targetR-(k:ℝ)*A) ((k:ℝ)*usualTime A i-targetR) := by
  have H := repeated_fixedWindow_endpoint_bound p n k hk
    (U:=A) (V:=usualTime A i) hA0 (by unfold usualTime; linarith only [hA]) hn hN
  rwa [hz A le_rfl,sub_zero] at H

end JSP000299.S8
