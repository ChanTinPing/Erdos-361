import JSP000299.S8.OrdinaryRows
import JSP000299.S8.ConstantWindowCover

open Filter Topology
namespace JSP000299.S8
open Certificates
set_option maxHeartbeats 500000

theorem ordinary_cell_3 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/70:ℝ)≤A) (hb : A≤(6/7:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 4)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3=F capR := by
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
  have H1 := usualZ_window F A hT [(3,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(4,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(6,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  linarith only [Tail,ha,hb,H0,H1,H2,H3]

theorem ordinary_cell_4 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (6/7:ℝ)≤A) (hb : A≤(107/119:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 4)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3=F capR := by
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
  have H1 := usualZ_window F A hT [(3,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(1,0),(1,1),(2,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(1,1),(3,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  linarith only [Tail,ha,hb,H0,H1,H2,H3]

theorem ordinary_cell_5 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (107/119:ℝ)≤A) (hb : A≤(13/14:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 4)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(2,0),(1,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(2,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(1,1),(3,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(2,2),(4,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  linarith only [Tail,ha,hb,H0,H1,H2,H3]

theorem ordinary_cell_6 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (13/14:ℝ)≤A) (hb : A≤(107/112:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 4)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(2,0),(1,2)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  have H1 := usualZ_window F A hT [(1,0),(2,1)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H1
  have H2 := usualZ_window F A hT [(2,1),(3,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H2
  have H3 := usualZ_window F A hT [(4,2),(1,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H3
  linarith only [Tail,ha,hb,H0,H1,H2,H3]

theorem ordinary_cell_7 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i)
    (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (48/49:ℝ)≤A) (hb : A≤(251/252:ℝ)) : F capR≤1 := by
  have hp := hT.positive
  have hm := (realized_standard_prefix_bounds p).1
  have hu := (realized_standard_prefix_bounds p).2.2
  have hLast : F (usualTime A 4)=0 := hz _ (by norm_num [usualTime,capR]; linarith only [ha])
  have hZ (i : ℕ) : 0≤usualZ F A i := by
    unfold usualZ aperyMass
    exact sub_nonneg.mpr (hm (sub_le_self _ hp.le))
  have Tail : usualZ F A 0+usualZ F A 1+usualZ F A 2+usualZ F A 3=F capR := by
    simp only [usualZ_delta,Nat.reduceAdd]
    rw [hLast,show usualTime A 0=capR by simp [usualTime]]
    ring_nf
  have H0 := usualZ_window F A hT [(1,0),(1,1),(1,2),(1,3)]
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      all_goals norm_num [usualTime,capR] <;> linarith only [ha,hb])
    (by norm_num [usualTime,capR,targetR] <;> linarith only [ha])
  norm_num at H0
  linarith only [Tail,ha,hb,H0]

theorem ordinary_layers_4 {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ}
    (p : RealizedPrefixLimit S r F) (n : ℕ→ℕ) (A : ℝ)
    (hn : ∀ᶠ i in atTop,n i∉S i) (hN : Tendsto (fun i => (n i:ℝ)/r i) atTop (𝓝 targetR))
    (hT : TrueAperyModulus F targetR A) (hz : ∀ t≤A,F t=0)
    (ha : (59/70:ℝ)≤A) (hb : A≤(59/56:ℝ))
    (hole0 : (107/112:ℝ)≤A → A≤(48/49:ℝ) → F capR≤1)
    (hole1 : (251/252:ℝ)≤A → A≤(59/56:ℝ) → F capR≤1)
    : F capR≤1 := by
  by_cases h0 : A≤(6/7:ℝ)
  · exact ordinary_cell_3 p n A hn hN hT hz ha h0
  by_cases h1 : A≤(107/119:ℝ)
  · exact ordinary_cell_4 p n A hn hN hT hz (lt_of_not_ge h0).le h1
  by_cases h2 : A≤(13/14:ℝ)
  · exact ordinary_cell_5 p n A hn hN hT hz (lt_of_not_ge h1).le h2
  by_cases h3 : A≤(107/112:ℝ)
  · exact ordinary_cell_6 p n A hn hN hT hz (lt_of_not_ge h2).le h3
  by_cases h4 : A≤(48/49:ℝ)
  · exact hole0 (lt_of_not_ge h3).le h4
  by_cases h5 : A≤(251/252:ℝ)
  · exact ordinary_cell_7 p n A hn hN hT hz (lt_of_not_ge h4).le h5
  exact hole1 (lt_of_not_ge h5).le hb

end JSP000299.S8
