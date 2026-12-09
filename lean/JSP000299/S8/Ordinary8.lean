import JSP000299.S8.OrdinaryRows
import JSP000299.S8.ConstantWindowCover

open Filter Topology
namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 500000

theorem ordinary_cell_17 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/126:ℝ)≤A) (hb : A≤(1/2:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 8)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3+usualZ F A 4+usualZ F A 5+usualZ F A 6+usualZ F A 7=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(1,0),(1,1),(1,6),(1,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(1,3),(1,4),(1,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(1,1),(1,3),(1,4),(1,6)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(2,2),(2,5)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  linarith only [Tail,ha,hb,H0,H1,H2,H3]

theorem ordinary_cell_18 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (1/2:ℝ)≤A) (hb : A≤(59/112:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 8)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3+usualZ F A 4+usualZ F A 5+usualZ F A 6+usualZ F A 7=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(1,0),(1,2),(1,5),(1,6)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(2,3),(1,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(2,1),(1,5),(1,6)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(1,1),(2,3),(1,6)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  have H4 := usualZ_window F A hT [(1,1),(3,4)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H4
  have H5 := usualZ_window F A hT [(3,2),(1,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H5
  have H6 := usualZ_window F A hT [(2,2),(1,6),(4,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H6
  have H7 := usualZ_window F A hT [(1,3),(1,4),(2,5),(3,7)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H7
  have T7 : usualZ F A 7=F (usualTime A 7) := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast]
    ring_nf
  have H8 := usualTail_endpoint p n A 7 19 (by decide) hn hN hz hp
    (by norm_num [capR]; linarith only [hb])
  have E := affine_le_on_real_cell (a:=(10:ℝ)) (b:=(-19:ℝ)) (u:=(981/14:ℝ)) (v:=(-133:ℝ)) ha hb (by norm_num) (by norm_num)
  rw [max_eq_right (by norm_num [usualTime,capR,targetR]; linarith only [E]),←T7] at H8
  norm_num [usualTime,capR,targetR] at H8
  linarith only [Tail,ha,hb,H0,H1,H2,H3,H4,H5,H6,H7,H8]

theorem ordinary_layers_8 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/126:ℝ)≤A) (hb : A≤(59/112:ℝ))
    : F capR≤1 := by
  by_cases h0 : A≤(1/2:ℝ)
  · exact ordinary_cell_17 p n A hn hN hT hz ha h0
  exact ordinary_cell_18 p n A hn hN hT hz (lt_of_not_ge h0).le hb

end JSP000299.S8
