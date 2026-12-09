import JSP000299.Certificates.LastCrossingThreeMiddleBounds
import JSP000299.Certificates.FastSparse

/-! Tagged true-modulus rows and disjoint forbidden physical slices for S9. -/
namespace JSP000299.Certificates.LastCrossingThreeBoxes

local notation "C₀" => ((37 : ℝ)/9)
local notation "N₀" => ((28 : ℝ)/3)

structure Rect where
  H : ℕ
  al : ℕ
  au : ℕ
  bl : ℕ
  bu : ℕ

def Rect.q (r : Rect) (i : ℕ) : ℚ := (i : ℚ) / r.H
def Rect.t (r : Rect) (i : ℕ) : ℚ := 37/9 - r.q i
def Rect.a0 (r : Rect) := r.q r.al
def Rect.a1 (r : Rect) := r.q r.au
def Rect.b0 (r : Rect) := r.q r.bl
def Rect.b1 (r : Rect) := r.q r.bu
def Rect.mass (r : Rect) : ℚ := 4/3-r.a1
def Rect.lo (r : Rect) (k : Fin 6) : ℕ :=
  ![r.al,r.bl,2*r.al,r.al+r.bl,2*r.bl,3*r.al] k
def Rect.hi (r : Rect) (k : Fin 6) : ℕ :=
  ![r.au,r.bu,2*r.au,r.au+r.bu,2*r.bu,3*r.au] k
def period (A B : ℝ) (k : Fin 6) : ℝ := ![A,B,2*A,A+B,2*B,3*A] k
def Rect.contains (r : Rect) (A B : ℝ) : Prop :=
  (r.a0:ℝ)≤A ∧ A≤(r.a1:ℝ) ∧ (r.b0:ℝ)≤B ∧ B≤(r.b1:ℝ)

structure Profile (F : ℝ→ℝ) (A B : ℝ) : Prop where
  mono : Monotone F
  lip : ∀ s t, s≤t → F t-F s≤t-s
  nonneg : ∀ t, 0≤F t
  vanish : ∀ t≤A, F t=0
  aMin : 10/9≤A
  aMax : A≤92/75
  bMin : 8/5≤B
  upperGap : B≤lastCrossingGap A-A
  earlyTop : B≤C₀-2*A
  earlyMass : 4/3-A<F (C₀-2*A)
  earlySpan : F (C₀-2*A)≤B-A
  plateau : F (C₀-2*A)=F B
  moduli : ∀ b∈[A,B,2*A,A+B,2*B,3*A], TrueAperyModulus F N₀ b
  smallLev : 7/6≤A → A≤199/168 → B≤137/84 → F C₀≤1
  flat : ∀ (gap : Bool) (u v w : ℕ) (L R : ℝ), 0≤L → L≤R →
    (if gap then (3:ℝ)/2 else lastCrossingGap A)≤(u:ℝ)*L+(v:ℝ)*A+(w:ℝ)*B →
    (u:ℝ)*R+(v:ℝ)*A+(w:ℝ)*B≤(if gap then (8:ℝ)/5 else 3) →
    F R=F L

structure Arc where
  s : ℚ
  t : ℚ
  gap : Bool
  u : ℕ
  v : ℕ
  w : ℕ

def Arc.good (r : Rect) (g : Arc) : Prop :=
  0≤g.s ∧ g.s≤g.t ∧
  (if g.gap then 3/2 else 14/3-3*r.a0/2)≤g.u*g.s+g.v*r.a0+g.w*r.b0 ∧
  g.u*g.t+g.v*r.a1+g.w*r.b1≤(if g.gap then 8/5 else 3)

instance (r : Rect) (g : Arc) : Decidable (g.good r) := by unfold Arc.good; infer_instance

def arcsGood (r : Rect) (l t : ℚ) : List Arc → Bool
  | [] => decide (l≤t)
  | g::gs => decide (l≤g.s ∧ g.good r) && arcsGood r g.t t gs

def arcLength (arcs : List Arc) : ℚ := (arcs.map fun g => g.t-g.s).sum

theorem Arc.sound {r : Rect} {F : ℝ→ℝ} {A B : ℝ} (hp : Profile F A B)
    (hb : r.contains A B) (g : Arc) (hg : g.good r) :
    F (g.t:ℝ)=F (g.s:ℝ) := by
  rcases hb with ⟨a0,a1,b0,b1⟩
  rcases hg with ⟨h0,hst,hl,hr⟩
  apply hp.flat g.gap g.u g.v g.w
  · exact_mod_cast h0
  · exact_mod_cast hst
  · have aq : (g.u:ℝ)*(g.s:ℝ)+(g.v:ℝ)*(r.a0:ℝ)+(g.w:ℝ)*(r.b0:ℝ)≤
        (g.u:ℝ)*(g.s:ℝ)+(g.v:ℝ)*A+(g.w:ℝ)*B := by gcongr
    cases hg : g.gap <;> simp only [hg,Bool.false_eq_true,if_false,if_true] at hl ⊢
    · have hq : (14:ℝ)/3-3*(r.a0:ℝ)/2 ≤
          (g.u:ℝ)*(g.s:ℝ)+(g.v:ℝ)*(r.a0:ℝ)+(g.w:ℝ)*(r.b0:ℝ) := by
        simpa using (Rat.cast_le (K:=ℝ)).mpr hl
      unfold lastCrossingGap
      exact (by linarith only [a0] : ((28:ℝ)/3-3*A)/2≤14/3-3*(r.a0:ℝ)/2).trans (hq.trans aq)
    · exact (by simpa using (Rat.cast_le (K:=ℝ)).mpr hl :
          (3:ℝ)/2≤(g.u:ℝ)*(g.s:ℝ)+(g.v:ℝ)*(r.a0:ℝ)+(g.w:ℝ)*(r.b0:ℝ)).trans aq
  · have aq : (g.u:ℝ)*(g.t:ℝ)+(g.v:ℝ)*A+(g.w:ℝ)*B≤
        (g.u:ℝ)*(g.t:ℝ)+(g.v:ℝ)*(r.a1:ℝ)+(g.w:ℝ)*(r.b1:ℝ) := by gcongr
    cases hg : g.gap <;> simp only [hg,Bool.false_eq_true,if_false,if_true] at hr ⊢
    all_goals exact aq.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr hr)

theorem arcs_bound {r : Rect} {F : ℝ→ℝ} {A B : ℝ} (hp : Profile F A B)
    (hb : r.contains A B) (t : ℚ) (xs : List Arc) (l : ℚ) (hs : arcsGood r l t xs = true) :
    F (t:ℝ)-F (l:ℝ)≤(t:ℝ)-(l:ℝ)-(arcLength xs:ℝ) := by
  induction xs generalizing l with
  | nil =>
    have h : l≤t := of_decide_eq_true hs
    simpa [arcLength] using hp.lip (l:ℝ) (t:ℝ) (by exact_mod_cast h)
  | cons g xs ih =>
    simp only [arcsGood,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hm := hp.lip (l:ℝ) (g.s:ℝ) (by exact_mod_cast hs.1.1)
    have he := g.sound hp hb hs.1.2
    have ht := ih _ hs.2
    simp [arcLength] at ht ⊢
    linarith only [hm,he,ht]

theorem Rect.q_add (r : Rect) (i j : ℕ) : r.q (i+j) = r.q i + r.q j := by
  simp [Rect.q,add_div]
theorem Rect.q_mul (r : Rect) (i j : ℕ) : r.q (i*j) = i * r.q j := by
  simp [Rect.q,mul_div_assoc]

theorem Rect.t_shift (r : Rect) (i j : ℕ) :
    ((r.t (i+j):ℚ):ℝ) = (r.t i:ℝ) - (r.q j:ℝ) := by
  rw [Rect.t,r.q_add]
  push_cast
  unfold Rect.t
  push_cast
  ring

theorem Rect.t_mono (r : Rect) {i j : ℕ} (h : i≤j) : r.t j≤r.t i := by
  unfold Rect.t Rect.q
  have h' : (i:ℚ)≤j := by exact_mod_cast h
  exact sub_le_sub_left (div_le_div_of_nonneg_right h' (by positivity)) _

private theorem mod_bounds {r : Rect} {A B : ℝ} (h : r.contains A B) (k : Fin 6) :
    (r.q (r.lo k):ℝ)≤period A B k ∧ period A B k≤(r.q (r.hi k):ℝ) := by
  rcases h with ⟨al,au,bl,bu⟩
  unfold Rect.a0 at al
  unfold Rect.a1 at au
  unfold Rect.b0 at bl
  unfold Rect.b1 at bu
  fin_cases k <;> simp [Rect.lo,Rect.hi,period,Rect.q_add,Rect.q_mul] <;>
    constructor <;> push_cast <;> linarith only [al,au,bl,bu]

private theorem mod_true {F : ℝ→ℝ} {A B : ℝ}
    (h : Profile F A B) (k : Fin 6) : TrueAperyModulus F N₀ (period A B k) := by
  apply h.moduli
  fin_cases k <;> simp [period]

inductive Row where
  | mono (i j : ℕ)
  | slice (i j : ℕ) (arcs : List Arc)
  | capacity (k : Fin 6) (i : ℕ)
  | transport (k : Fin 6) (i j : ℕ)
  | early (i j : ℕ)
  | mass (i : ℕ)
  | window (k : Fin 6) (is : List ℕ)

def Row.good (r : Rect) : Row → Bool
  | .mono i j | .transport _ i j => decide (i≤j)
  | .slice i j xs => arcsGood r (max r.a0 (r.t j)) (r.t i) xs
  | .capacity .. => true
  | .early i j => decide (r.b1≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤37/9-2*r.a1)
  | .mass i => decide (37/9-2*r.a0≤r.t i)
  | .window k is =>
      is.all (fun i => decide (0≤r.t i)) && decide ((is.map r.t).sum ≤ 28/3+r.q (r.lo k))

abbrev RawTerms := List (ℕ×ℚ)
def rawValue (x : ℕ→ℝ) : RawTerms → ℝ
  | [] => 0
  | (i,c)::xs => (c:ℝ)*x i + rawValue x xs

def Row.terms (r : Rect) : Row → RawTerms
  | .mono i j => [(j,1),(i,-1)]
  | .slice i j _ | .early i j => [(i,1),(j,-1)]
  | .capacity k i => [(i,1),(i+r.lo k,-1)]
  | .transport k i j => [(j,1),(j+r.lo k,-1),(i,-1),(i+r.hi k,1)]
  | .mass i => [(i,-1)]
  | .window k is => is.flatMap (fun i => [(i,1),(i+r.lo k,-1)])

def Row.rhs (r : Rect) : Row → ℚ
  | .slice i j xs => r.t i-max r.a0 (r.t j)-arcLength xs
  | .capacity k _ | .window k _ => r.q (r.hi k)
  | .mass _ => -r.mass
  | _ => 0

private theorem cast_sum (is : List ℕ) (t : ℕ→ℚ) :
    (( (is.map t).sum : ℚ):ℝ) = (is.map (fun i => (t i : ℝ))).sum := by
  induction is with
  | nil => simp
  | cons i is ih => simp [ih]

private theorem window_value (r : Rect) (F : ℝ→ℝ) (k : Fin 6) (is : List ℕ) :
    rawValue (fun i => F (r.t i:ℝ)) (Row.terms r (.window k is)) =
      ((is.map (fun i => (r.t i:ℝ))).map (aperyMass F (r.q (r.lo k):ℝ))).sum := by
  induction is with
  | nil => simp [Row.terms,rawValue]
  | cons i is ih =>
    change rawValue (fun i => F (r.t i:ℝ))
      ((i,1)::(i+r.lo k,-1)::Row.terms r (.window k is)) = _
    simp only [List.map_cons,List.sum_cons,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,
      neg_one_mul,Rect.t_shift,← ih,aperyMass]
    ring

theorem Row.sound {r : Rect} {F : ℝ→ℝ} {A B : ℝ}
    (h : Profile F A B) (hb : r.contains A B) (row : Row) (hr : row.good r = true) :
    rawValue (fun i => F (r.t i:ℝ)) (row.terms r) ≤ (row.rhs r:ℝ) := by
  rcases hb with ⟨al,au,bl,bu⟩
  have mods (k : Fin 6) := mod_bounds (r:=r) (A:=A) (B:=B) ⟨al,au,bl,bu⟩ k
  cases row with
  | mono i j =>
    have hij : i≤j := of_decide_eq_true hr
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hij
    have hh := h.mono ht
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [hh]
  | slice i j xs =>
    have hL :
        F ((max r.a0 (r.t j):ℚ):ℝ)=F (r.t j:ℝ) := by
      rcases le_total r.a0 (r.t j) with hle|hle
      · rw [max_eq_right hle]
      · rw [max_eq_left hle,h.vanish _ al,h.vanish _ ((by exact_mod_cast hle : (r.t j:ℝ)≤(r.a0:ℝ)).trans al)]
    have H := arcs_bound h ⟨al,au,bl,bu⟩ _ xs _ hr
    rw [hL] at H
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,
      neg_one_mul,add_zero,Rat.cast_sub]
    linarith only [H]
  | capacity k i =>
    have hh := uncertainModulus_capacity h.mono (mod_true h k) (mods k).1 (mods k).2 (r.t i:ℝ)
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,
      add_zero,Rect.t_shift]
    unfold aperyMass at hh
    linarith only [hh]
  | transport k i j =>
    have hij : i≤j := of_decide_eq_true hr
    have ht : (r.t j:ℝ)≤(r.t i:ℝ) := by exact_mod_cast r.t_mono hij
    have hh := uncertainModulus_translate h.mono (mod_true h k) (mods k).1 (mods k).2 ht
    simp only [Row.terms,Row.rhs,rawValue,Rat.cast_one,one_mul,Rat.cast_neg,neg_one_mul,
      add_zero,Rect.t_shift,Rat.cast_zero]
    linarith only [hh]
  | early i j =>
    have hg : r.b1≤r.t j ∧ r.t j≤r.t i ∧ r.t i≤37/9-2*r.a1 := of_decide_eq_true hr
    have hi : (r.t i:ℝ)≤C₀-2*A := by
      have ht : (r.t i:ℝ)≤37/9-2*(r.a1:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hg.2.2
      change (r.t i:ℝ)≤37/9-2*A
      linarith only [au,ht]
    have hj : B≤(r.t j:ℝ) := bu.trans (by exact_mod_cast hg.1)
    have H := (h.mono hi).trans (h.plateau.le.trans (h.mono hj))
    simp [Row.terms,Row.rhs,rawValue]
    linarith only [H]
  | mass i =>
    have hg : 37/9-2*r.a0≤r.t i := of_decide_eq_true hr
    have hg' : (37:ℝ)/9-2*(r.a0:ℝ)≤(r.t i:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hg
    have hm := h.mono (show C₀-2*A≤(r.t i:ℝ) by linarith only [hg',al])
    have H := h.earlyMass
    simp [Row.terms,Row.rhs,rawValue,Rect.mass]
    linarith only [hm,H,au]
  | window k is =>
    simp only [Row.good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hr
    rw [window_value,Row.rhs]
    refine uncertainModulus_window h.mono (mod_true h k) (mods k).1 (mods k).2 _ ?_ ?_
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact_mod_cast (hr.1 i hi)
    · rw [← cast_sum]
      change (((is.map r.t).sum:ℚ):ℝ)≤28/3+(r.q (r.lo k):ℝ)
      simpa using (Rat.cast_le (K:=ℝ)).mpr hr.2

end JSP000299.Certificates.LastCrossingThreeBoxes
