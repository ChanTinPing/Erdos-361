import JSP000299.S8.OrdinaryRows
import JSP000299.S8.ConstantWindowCover

open Filter Topology
namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 500000

theorem ordinary_cell_8 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/84:ℝ)≤A) (hb : A≤(3/4:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 5)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3+usualZ F A 4=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(3,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(1,2),(1,3),(1,4)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  linarith only [Tail,ha,hb,H0,H1]

theorem ordinary_cell_9 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (3/4:ℝ)≤A) (hb : A≤(166/217:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 5)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3+usualZ F A 4=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(2,0),(1,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(1,1),(1,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(3,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(2,2),(2,3),(1,4)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  have H4 := usualZ_window F A hT [(1,2),(1,3),(5,4)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H4
  linarith only [Tail,ha,hb,H0,H1,H2,H3,H4]

theorem ordinary_cell_10 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (166/217:ℝ)≤A) (hb : A≤(123/154:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 5)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3+usualZ F A 4=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(1,0),(1,1),(1,3),(1,4)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(4,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  linarith only [Tail,ha,hb,H0,H1]

theorem ordinary_layers_5 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/84:ℝ)≤A) (hb : A≤(59/70:ℝ))
    (hole0 : (123/154:ℝ)≤A → A≤(59/70:ℝ) → F capR≤1)
    : F capR≤1 := by
  by_cases h0 : A≤(3/4:ℝ)
  · exact ordinary_cell_8 p n A hn hN hT hz ha h0
  by_cases h1 : A≤(166/217:ℝ)
  · exact ordinary_cell_9 p n A hn hN hT hz (lt_of_not_ge h0).le h1
  by_cases h2 : A≤(123/154:ℝ)
  · exact ordinary_cell_10 p n A hn hN hT hz (lt_of_not_ge h1).le h2
  exact hole0 (lt_of_not_ge h2).le hb

end JSP000299.S8
