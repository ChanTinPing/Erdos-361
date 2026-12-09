import JSP000299.SmallCrossingExceptions67

open Filter Topology
namespace JSP000299
open Certificates

private theorem windowRow3 (F : ℝ → ℝ) {N a X Y Z : ℝ}
    (ha : TrueAperyModulus F N a) (u v w : ℕ) (hX : 0≤X) (hY : 0≤Y) (hZ : 0≤Z)
    (h : (u : ℝ)*X+(v : ℝ)*Y+(w : ℝ)*Z≤N+a) :
    (u : ℝ)*aperyMass F a X+(v : ℝ)*aperyMass F a Y+(w : ℝ)*aperyMass F a Z ≤ a := by
  let ts := (List.replicate u X ++ List.replicate v Y) ++ List.replicate w Z
  have ht (s : ℝ) (hs : s ∈ ts) : 0≤s := by
    rcases List.mem_append.mp hs with hxy|hz
    · rcases List.mem_append.mp hxy with hx|hy
      · rwa [List.eq_of_mem_replicate hx]
      · rwa [List.eq_of_mem_replicate hy]
    · rwa [List.eq_of_mem_replicate hz]
  have hB := ha.targetWindow ts ht
    (by simpa only [ts,List.sum_append,List.sum_replicate,nsmul_eq_mul] using h)
  simpa only [ts,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    using hB

private theorem windowRow4 (F : ℝ → ℝ) {N a X Y Z W : ℝ}
    (ha : TrueAperyModulus F N a) (u v w z : ℕ) (hX : 0≤X) (hY : 0≤Y) (hZ : 0≤Z) (hW : 0≤W)
    (h : (u : ℝ)*X+(v : ℝ)*Y+(w : ℝ)*Z+(z : ℝ)*W≤N+a) :
    (u : ℝ)*aperyMass F a X+(v : ℝ)*aperyMass F a Y+(w : ℝ)*aperyMass F a Z+
      (z : ℝ)*aperyMass F a W ≤ a := by
  let ts := ((List.replicate u X ++ List.replicate v Y) ++ List.replicate w Z) ++ List.replicate z W
  have ht (s : ℝ) (hs : s ∈ ts) : 0≤s := by
    rcases List.mem_append.mp hs with hxyz|hw
    · rcases List.mem_append.mp hxyz with hxy|hz
      · rcases List.mem_append.mp hxy with hx|hy
        · rwa [List.eq_of_mem_replicate hx]
        · rwa [List.eq_of_mem_replicate hy]
      · rwa [List.eq_of_mem_replicate hz]
    · rwa [List.eq_of_mem_replicate hw]
  have hB := ha.targetWindow ts ht
    (by simpa only [ts,List.sum_append,List.sum_replicate,nsmul_eq_mul] using h)
  simpa only [ts,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul]
    using hB

private theorem fiveLowBudget (F : ℝ → ℝ) (a : ℝ) (L : ℕ)
    (hLn : L=3 ∨ L=4) (ha : TrueAperyModulus F 30 a)
    (hzero : ∀ t≤a, F t=0) (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : (L:ℝ)*a≤6) (hhi : 7≤((L:ℝ)+1)*a) : F 7≤1 := by
  have hL : 2≤L := by omega
  have H := balanced_truncated_prefix_bound F 30 a 7 6 L (by decide) (by omega) ha hzero hunit
    (hlo.trans (by norm_num)) hhi (by norm_num)
  rcases hLn with h|h <;> subst L
  · have H' : F 7 ≤ 3*a/6 + max 0 (7-(30+7*a)/6) := by
      simpa only [Nat.reduceSub,Nat.reduceMul,Nat.reduceDiv,Nat.cast_ofNat,show (6:ℝ)+1=7 by norm_num] using H
    clear H
    by_cases hcut : 0≤7-(30+7*a)/6
    · rw [max_eq_right hcut] at H'
      norm_num at hhi
      linarith only [H',hhi]
    · rw [max_eq_left (le_of_not_ge hcut)] at H'
      norm_num at hlo
      linarith only [H',hlo]
  · have H' : F 7 ≤ 4*a/6 + max 0 (7-(30+10*a)/6) := by
      simpa only [Nat.reduceSub,Nat.reduceMul,Nat.reduceDiv,Nat.cast_ofNat,show (9:ℝ)+1=10 by norm_num] using H
    clear H
    by_cases hcut : 0≤7-(30+10*a)/6
    · rw [max_eq_right hcut] at H'
      norm_num at hhi
      linarith only [H',hhi]
    · rw [max_eq_left (le_of_not_ge hcut)] at H'
      norm_num at hlo
      linarith only [H',hlo]

/-- The complete four-layer band of the c=7/30 crossing. -/
theorem smallCrossing5_fourLayers (F : ℝ → ℝ) (a : ℝ)
    (ha : TrueAperyModulus F 30 a) (hzero : ∀ t≤a, F t=0)
    (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : 4*a≤7) (hhi : 7≤5*a) : F 7≤1 := by
  by_cases hcut : 4*a≤6
  · exact fiveLowBudget F a 4 (Or.inr rfl) ha hzero hunit (by exact_mod_cast hcut) (by exact_mod_cast hhi)
  let X := aperyMass F a 7
  let Y := aperyMass F a (7-a)
  let Z := aperyMass F a (7-2*a)
  let W := aperyMass F a (7-3*a)
  have hpart : F 7 = X+Y+Z+W := by
    unfold X Y Z W aperyMass
    rw [show 7-2*a=7-a-a by ring,show 7-3*a=7-a-a-a by ring,
      hzero (7-a-a-a-a) (by linarith)]
    ring
  have row (u v w z : ℕ) (h : (u:ℝ)*7+(v:ℝ)*(7-a)+(w:ℝ)*(7-2*a)+(z:ℝ)*(7-3*a)≤30+a) :
      (u:ℝ)*X+(v:ℝ)*Y+(w:ℝ)*Z+(z:ℝ)*W≤a :=
    windowRow4 F ha u v w z (by norm_num) (by linarith) (by linarith) (by linarith) h
  rw [hpart]
  by_cases h₁ : a≤63/38
  · have H₁ := row 0 1 4 4 (by norm_num; linarith)
    have H₂ := row 1 1 1 6 (by norm_num; linarith)
    have H₃ := row 1 4 0 1 (by norm_num; linarith)
    have H₄ := row 3 0 2 1 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃ H₄
    linarith only [H₁,H₂,H₃,H₄,h₁]
  by_cases h₂ : a≤17/10
  · have H₁ := row 1 3 2 0 (by norm_num; linarith)
    have H₂ := row 2 1 1 4 (by norm_num; linarith)
    have H₃ := row 2 1 3 0 (by norm_num; linarith)
    have H₄ := row 3 0 1 3 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃ H₄
    linarith only [H₁,H₂,H₃,H₄,h₂]
  · have H₁ := row 0 1 4 6 (by norm_num; linarith)
    have H₂ := row 0 2 5 1 (by norm_num; linarith)
    have H₃ := row 0 5 1 0 (by norm_num; linarith)
    have H₄ := row 3 2 0 0 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃ H₄
    linarith only [H₁,H₂,H₃,H₄,hlo]

theorem smallCrossing5_threeLayer_lowBudget (F : ℝ → ℝ) (a : ℝ)
    (ha : TrueAperyModulus F 30 a) (hzero : ∀ t≤a, F t=0)
    (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hlo : 3*a≤6) (hhi : 7≤4*a) : F 7≤1 :=
  fiveLowBudget F a 3 (Or.inl rfl) ha hzero hunit (by exact_mod_cast hlo) (by exact_mod_cast hhi)

/-- A limiting selected position cannot belong to the usable modulus gap,
including its endpoints. This applies also to limits of actual sums. -/
theorem smallCrossing_no_selected_gap
    {S : ℕ → AddSubmonoid ℕ} {scale : ℕ → ℝ} {F : ℝ → ℝ}
    (p : RealizedPrefixLimit S scale F) (n b : ℕ → ℕ) (m : ℕ) (a : ℝ) (hm : 2≤m)
    (hn : ∀ᶠ k in atTop, n k ∉ S k)
    (hdeep : ∀ d : ℕ, 0<d → ∀ᶠ k in atTop, d ∣ n k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 ((m : ℝ)*((m : ℝ)+1))))
    (hzero : ∀ t≤a, F t=0) (hunit : ∀ s t : ℝ, s≤t → F t-F s≤t-s)
    (hbad : 1<F ((m:ℝ)+2)) (B : ℝ) (hB : 0<B)
    (hb : ∀ᶠ k in atTop, b k∈S k) (hl : Tendsto (fun k => (b k:ℝ)/scale k) atTop (𝓝 B))
    (hbcap : B≤(m:ℝ)) (hfit : (m:ℝ)*((m:ℝ)+1-a)≤((m:ℝ)-1)*B) : False := by
  have H := certificate_trueAperyModulus_of_prefixLimit p n b hB hn hdeep hb hN hl
  have HH := smallCrossing_adjustableModulus F m a B (by omega) hbcap H hzero hunit
    (Or.inr (by nlinarith only [hfit]))
  exact not_lt_of_ge HH hbad

noncomputable def fifthGap (a : ℝ) := (30-5*a)/4

/-- Three-layer row bounds at c=7/30, including the two-layer subtotal
retained in the narrow final physical window. -/
theorem smallCrossing5_threeLayers_rows (F : ℝ → ℝ) (a : ℝ)
    (ha : TrueAperyModulus F 30 a) (hzero : ∀ t≤a, F t=0)
    (hmono : Monotone F) (hplateau : F (7-a)=F (fifthGap a))
    (hlo : 2≤a) (hhi : 3*a≤7) :
    F 7 ≤ 5*a/13+F (7-2*a) ∧ (a≤208/97 → F 7≤1) := by
  let D := fifthGap a
  let X := aperyMass F a 7
  let Y := aperyMass F a (7-a)
  let Z := aperyMass F a (7-2*a)
  have hd : D≤7-a := by dsimp [D,fifthGap]; linarith
  have hdy : aperyMass F a D = Y := by
    apply le_antisymm (ha.monotone hd)
    change F (7-a)-F (7-a-a)≤F D-F (D-a)
    rw [show F (7-a)=F D from hplateau]
    have H := hmono (show D-a≤7-a-a by linarith)
    linarith only [H]
  have hz : Z = F (7-2*a) := by
    unfold Z aperyMass
    rw [hzero (7-2*a-a) (by linarith),sub_zero]
  have hpart : F 7=X+Y+Z := by
    dsimp [X,Y,Z,aperyMass]
    rw [show 7-2*a=7-a-a by ring,hzero (7-a-a-a) (by linarith)]
    ring
  have row (u v w : ℕ) (h : (u:ℝ)*7+(v:ℝ)*D+(w:ℝ)*(7-2*a)≤30+a) :
      (u:ℝ)*X+(v:ℝ)*Y+(w:ℝ)*Z≤a := by
    simpa only [X,Z,hdy] using windowRow3 F ha u v w (by norm_num)
      (by dsimp [D,fifthGap]; linarith : 0≤D) (by linarith : 0≤7-2*a) h
  have Hd : D=(30-5*a)/4 := rfl
  constructor
  · have H₁ := row 1 5 0 (by norm_num; linarith)
    have H₂ := row 3 2 0 (by norm_num; linarith)
    norm_num at H₁ H₂
    rw [hpart,←hz]
    linarith only [H₁,H₂]
  intro hb
  rw [hpart]
  by_cases h₁ : a≤32/15
  · have H₁ := row 1 2 5 (by norm_num; linarith)
    have H₂ := row 1 5 0 (by norm_num; linarith)
    have H₃ := row 3 1 2 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃
    linarith only [H₁,H₂,H₃,h₁]
  · have H₁ := row 0 6 1 (by norm_num; linarith)
    have H₂ := row 2 3 1 (by norm_num; linarith)
    have H₃ := row 3 0 4 (by norm_num; linarith)
    norm_num at H₁ H₂ H₃
    linarith only [H₁,H₂,H₃,hb]

/-- Two-layer rows for c=7/30. They close through a=3, and provide the
endpoint-bound coefficients in the remaining interval. -/
theorem smallCrossing5_twoLayers_rows (F : ℝ → ℝ) (a : ℝ)
    (ha : TrueAperyModulus F 30 a) (hzero : ∀ t≤a, F t=0)
    (hplateau : F (7-a)=F (fifthGap a))
    (hlo : 7≤3*a) (hhi : 2*a≤7) :
    (5/2≤a → F 7≤a/4+3*F (fifthGap a)/4) ∧ (a≤3 → F 7≤1) := by
  let D := fifthGap a
  let X := aperyMass F a 7
  let Y := F (fifthGap a)
  have hy : aperyMass F a (7-a)=Y := by
    rw [aperyMass,hzero (7-a-a) (by linarith),sub_zero,hplateau]
  have Hd : D=(30-5*a)/4 := rfl
  have hDY : aperyMass F a D=Y := by
    rw [aperyMass,hzero (D-a) (by linarith),sub_zero]
  have hpart : F 7=X+Y := by
    unfold X Y aperyMass
    rw [hplateau,sub_add_cancel]
  have row (u v : ℕ) (h : (u:ℝ)*7+(v:ℝ)*D≤30+a) :
      (u:ℝ)*X+(v:ℝ)*Y≤a := by
    simpa only [X,hDY] using apery_two_threshold_row F ha u v
      (by norm_num) (by linarith : 0≤D) h
  constructor
  · intro h
    have H := row 4 1 (by norm_num; linarith)
    norm_num at H
    rw [hpart]
    linarith only [H]
  intro hMax
  rw [hpart]
  by_cases h₁ : a≤5/2
  · have row' (u v : ℕ) (h : (u:ℝ)*7+(v:ℝ)*(7-a)≤30+a) :
        (u:ℝ)*X+(v:ℝ)*Y≤a := by
      simpa only [X,hy] using apery_two_threshold_row F ha u v
        (by norm_num) (by linarith : 0≤7-a) h
    have H₁ := row' 2 3 (by norm_num; linarith)
    have H₂ := row' 3 2 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith only [H₁,H₂,h₁]
  by_cases h₂ : a≤14/5
  · have H₁ := row 2 4 (by norm_num; linarith)
    have H₂ := row 4 1 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith only [H₁,H₂,h₂]
  by_cases h₃ : a≤23/8
  · have H₁ := row 1 6 (by norm_num; linarith)
    have H₂ := row 4 1 (by norm_num; linarith)
    norm_num at H₁ H₂
    linarith only [H₁,H₂,h₃]
  · have H := row 3 3 (by norm_num; linarith)
    norm_num at H
    linarith only [H,hMax]

end JSP000299
