import JSP000299.Certificates.SixLayerForbidden
import JSP000299.Certificates.PhysicalPhaseRows

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

/-- A certified parity cut with an explicit Lev fold and one of the two
affine branches used to lower-bound the forbidden right endpoint. -/
structure SixPhaseHole where
  left : ℚ
  right : ℚ
  j : ℕ
  k : ℕ
  parity : ℕ
  spanBranch : Bool

namespace SixPhaseHole

def Wq (a : ℚ) : ℚ := 1-10*a/7
def spanQ (a : ℚ) (g : ℕ) (branch : Bool) : ℚ :=
  if branch then (28/3-(if g=1 then 13 else 12)*a-2*(g:ℚ)*Wq a)/(if g=1 then 11 else 10)
  else 37/9-6*a
def edgeLowQ (a : ℚ) (g j k : ℕ) : ℚ := (28/3-(j:ℚ)*(a+(g:ℚ)*Wq a))/(k:ℚ)
def edgeHighQ (a : ℚ) (g j k : ℕ) (branch : Bool) : ℚ :=
  (28/3-(j:ℚ)*a-2*spanQ a g branch+2*(g:ℚ)*Wq a)/(k:ℚ)
def timeQ (a : ℚ) (Q i : ℕ) : ℚ := 37/9-(i:ℚ)*a/(Q:ℚ)

def Valid (g Q u d : ℕ) (lo hi : ℚ) (x : SixPhaseHole) : Prop :=
  2≤x.j ∧ 0<x.k ∧ x.parity<2 ∧ (g=1 ∨ (x.k*x.parity+x.j)%2=0) ∧
  0≤x.left ∧ x.left<x.right ∧ timeQ lo Q (u+d)≤x.left ∧ x.right≤timeQ hi Q u ∧
  edgeLowQ lo g x.j x.k≤x.left ∧ edgeLowQ hi g x.j x.k≤x.left ∧
  x.right≤edgeHighQ lo g x.j x.k x.spanBranch ∧ x.right≤edgeHighQ hi g x.j x.k x.spanBranch

instance (g Q u d : ℕ) (lo hi : ℚ) (x : SixPhaseHole) : Decidable (x.Valid g Q u d lo hi) := by
  unfold Valid
  infer_instance

private theorem linear_bound {lo hi β a b c d : ℝ} (hlo : lo≤β) (hhi : β≤hi)
    (h₀ : a+b*lo≤c+d*lo) (h₁ : a+b*hi≤c+d*hi) : a+b*β≤c+d*β := by
  rcases le_total b d with h|h
  · have H := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr h)
    nlinarith only [H,h₀]
  · have H := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr h)
    nlinarith only [H,h₁]

noncomputable def spanR (a : ℝ) (g : ℕ) (branch : Bool) : ℝ :=
  if branch then (N₀-(if g=1 then 13 else 12)*a-2*(g:ℝ)*sixMassFloor a)/(if g=1 then 11 else 10)
  else C₀-6*a
noncomputable def highR (a : ℝ) (g j k : ℕ) (branch : Bool) : ℝ :=
  (N₀-(j:ℝ)*a-2*spanR a g branch+2*(g:ℝ)*sixMassFloor a)/(k:ℝ)

private theorem cast_low (a : ℚ) (g j k : ℕ) :
    ((edgeLowQ a g j k:ℚ):ℝ)=sixForbiddenLo (a:ℝ) g j k := by
  norm_num [edgeLowQ,sixForbiddenLo,sixMassFloor,Wq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]

private theorem cast_upper (a : ℚ) (g j k : ℕ) (branch : Bool) :
    ((edgeHighQ a g j k branch:ℚ):ℝ)=highR (a:ℝ) g j k branch := by
  cases branch <;> by_cases h : g=1 <;>
    norm_num [h,edgeHighQ,highR,spanQ,spanR,sixMassFloor,Wq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]

private theorem low_linear (A : ℝ) (g j k : ℕ) :
    sixForbiddenLo A g j k=(N₀-(j:ℝ)*g)/k+((j:ℝ)*(10*(g:ℝ)/7-1)/k)*A := by
  unfold sixForbiddenLo sixMassFloor
  ring

private theorem high_linear (A : ℝ) (g j k : ℕ) (branch : Bool) :
    highR A g j k branch =
    highR 0 g j k branch+(highR 1 g j k branch-highR 0 g j k branch)*A := by
  cases branch <;> by_cases h : g=1 <;>
    norm_num [h,highR,spanR,sixMassFloor] <;> ring

theorem realBounds {g Q u d : ℕ} {lo hi : ℚ} {A : ℝ} {s : SixPhaseHole}
    (v : s.Valid g Q u d lo hi) (hlo : (lo:ℝ)≤A) (hhi : A≤(hi:ℝ)) :
    phaseTime C₀ A Q (u+d)≤(s.left:ℝ) ∧ (s.right:ℝ)≤phaseTime C₀ A Q u ∧
    sixForbiddenLo A g s.j s.k≤(s.left:ℝ) ∧ (s.right:ℝ)≤sixForbiddenHi A g s.j s.k := by
  obtain ⟨_,_,_,_,_,_,hl,hr,hL,hR,hU,hV⟩ := v
  have ht {a b : ℝ} (h : a≤b) (i : ℕ) :
      phaseTime C₀ b Q i≤phaseTime C₀ a Q i :=
    sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i)) (Nat.cast_nonneg Q)) _
  have hc (a : ℚ) (i : ℕ) : ((timeQ a Q i:ℚ):ℝ)=phaseTime C₀ (a:ℝ) Q i := by
    norm_num [timeQ,phaseTime,Rat.cast_sub,Rat.cast_div,Rat.cast_mul]
  have hl' := Rat.cast_mono (K:=ℝ) hl
  have hr' := Rat.cast_mono (K:=ℝ) hr
  rw [hc] at hl' hr'
  refine ⟨(ht hlo _).trans hl',hr'.trans (ht hhi _),?_,?_⟩
  · have h1 := Rat.cast_mono (K:=ℝ) hL
    have h2 := Rat.cast_mono (K:=ℝ) hR
    rw [cast_low,low_linear] at h1 h2
    rw [low_linear]
    have hh := linear_bound (c:=(s.left:ℝ)) (d:=0) hlo hhi (by simpa only [zero_mul,add_zero] using h1)
      (by simpa only [zero_mul,add_zero] using h2)
    simpa only [zero_mul,add_zero] using hh
  · have h1 := Rat.cast_mono (K:=ℝ) hU
    have h2 := Rat.cast_mono (K:=ℝ) hV
    rw [cast_upper,high_linear] at h1 h2
    have h := linear_bound (a:=(s.right:ℝ)) (b:=0) hlo hhi
      (by simpa only [zero_mul,add_zero] using h1) (by simpa only [zero_mul,add_zero] using h2)
    have h' : (s.right:ℝ)≤highR A g s.j s.k s.spanBranch := by
      rw [high_linear]
      simpa only [zero_mul,add_zero] using h
    apply h'.trans
    have hK : 0≤(s.k:ℝ) := Nat.cast_nonneg _
    unfold highR sixForbiddenHi
    apply div_le_div_of_nonneg_right _ hK
    have hs : sixSpanUpper A g (if g=1 then 13 else 12)≤spanR A g s.spanBranch := by
      cases hB : s.spanBranch <;> by_cases hG : g=1
      · norm_num [hB,hG,sixSpanUpper,spanR]
      · norm_num [hB,hG,sixSpanUpper,spanR]
      · norm_num [hB,hG,sixSpanUpper,spanR]
      · norm_num [hB,hG,sixSpanUpper,spanR]
    linarith only [hs]

theorem eventual_forbidden
    {S : ℕ→AddSubmonoid ℕ} {r : ℕ→ℝ} {F : ℝ→ℝ} {A : ℝ}
    {g Q u d : ℕ} {lo hi : ℚ} {s : SixPhaseHole}
    (p : JSP000299.RealizedPrefixLimit S r F) (src : SixForbiddenProfile S r F A g)
    (v : s.Valid g Q u d lo hi) (hlo : (lo:ℝ)≤A) (hhi : A≤(hi:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ i in atTop,∀ x,⌊((s.left:ℝ)+ε)*r i⌋₊≤x →
      x≤⌊((s.right:ℝ)-ε)*r i⌋₊→x%2=s.parity→x∉S i := by
  have h := realBounds v hlo hhi
  obtain ⟨hj,hk,hr,hq,hs0,hsr,_,_,_,_,_,_⟩ := v
  have hL : (0:ℝ)≤(s.left:ℝ) := by exact_mod_cast hs0
  have hLR : (s.left:ℝ)<(s.right:ℝ) := by exact_mod_cast hsr
  let δ := min ε (((s.right:ℝ)-(s.left:ℝ))/3)
  have hd₀ : 0<δ := lt_min hε (by linarith only [hLR])
  have hd₁ : δ≤ε := min_le_left _ _
  have hd₂ : δ≤((s.right:ℝ)-(s.left:ℝ))/3 := min_le_right _ _
  let U := (s.left:ℝ)+δ
  let V := (s.right:ℝ)-δ
  have H := src.forbidden s.j s.k s.parity hj hk hq (U:=U) (V:=V)
    (by dsimp [U]; linarith only [hL,hd₀]) (by dsimp [U,V]; linarith only [hLR,hd₂])
    (by dsimp [U]; linarith only [h.2.2.1,hd₀])
    (by dsimp [V]; linarith only [h.2.2.2,hd₀])
  filter_upwards [H,p.scaleTop.eventually (eventually_ge_atTop (0:ℝ))] with i hi hp
  intro x hx hu hxq hmem
  have H1 : U≤(s.left:ℝ)+ε := add_le_add_right hd₁ _
  have H2 : (s.right:ℝ)-ε≤V := sub_le_sub_left hd₁ _
  exact hi x
    ((Nat.floor_le_floor (mul_le_mul_of_nonneg_right H1 hp)).trans hx)
    (hu.trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right H2 hp))) hmem hxq

end SixPhaseHole
end JSP000299.Certificates

namespace JSP000299.Certificates.SixPhaseHole

def earlyBoundQ (g : ℕ) (lo hi : ℚ) : ℚ :=
  min (max (spanQ lo g false) (spanQ hi g false)) (max (spanQ lo g true) (spanQ hi g true))/(g:ℚ)

private theorem cast_span (a : ℚ) (g : ℕ) (branch : Bool) :
    ((spanQ a g branch:ℚ):ℝ)=spanR (a:ℝ) g branch := by
  cases branch <;> by_cases h : g=1 <;>
    norm_num [h,spanQ,spanR,sixMassFloor,Wq,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]

private theorem span_linear (A : ℝ) (g : ℕ) (branch : Bool) :
    spanR A g branch = spanR 0 g branch+(spanR 1 g branch-spanR 0 g branch)*A := by
  cases branch <;> by_cases h : g=1 <;> norm_num [h,spanR,sixMassFloor] <;> ring

theorem early_bound_cast {g : ℕ} {A : ℝ} {lo hi : ℚ} (hlo : (lo:ℝ)≤A) (hhi : A≤(hi:ℝ)) :
    sixSpanUpper A g (if g=1 then 13 else 12)/(g:ℝ) ≤ (earlyBoundQ g lo hi:ℝ) := by
  have hmax (b : Bool) : spanR A g b≤max (spanR (lo:ℝ) g b) (spanR (hi:ℝ) g b) := by
    have h := linear_bound (a:=spanR 0 g b) (b:=spanR 1 g b-spanR 0 g b)
      (c:=max (spanR (lo:ℝ) g b) (spanR (hi:ℝ) g b)) (d:=0) hlo hhi
      (by rw [zero_mul,add_zero,←span_linear (lo:ℝ) g b]; exact le_max_left _ _)
      (by rw [zero_mul,add_zero,←span_linear (hi:ℝ) g b]; exact le_max_right _ _)
    rw [span_linear]
    simpa only [zero_mul,add_zero] using h
  have h₀ : sixSpanUpper A g (if g=1 then 13 else 12)≤spanR A g false := by
    by_cases h : g=1 <;> norm_num [h,sixSpanUpper,spanR] <;> exact min_le_left _ _
  have h₁ : sixSpanUpper A g (if g=1 then 13 else 12)≤spanR A g true := by
    by_cases h : g=1 <;> norm_num [h,sixSpanUpper,spanR] <;> exact min_le_right _ _
  have H := div_le_div_of_nonneg_right (le_min (h₀.trans (hmax false)) (h₁.trans (hmax true))) (Nat.cast_nonneg g)
  simpa only [earlyBoundQ,Rat.cast_div,Rat.cast_min,Rat.cast_max,Rat.cast_natCast,cast_span] using H

end JSP000299.Certificates.SixPhaseHole
