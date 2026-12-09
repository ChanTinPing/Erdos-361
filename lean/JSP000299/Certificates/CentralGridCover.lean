import JSP000299.Certificates.CentralTypedRows

namespace JSP000299.Certificates.CentralTyped

local notation "C₀" => ((37 : ℝ)/9)

def coarseRect (a m : ℕ) : Rect := ⟨72,a/2,m/2⟩
def fineRect (a m : ℕ) : Rect := ⟨144,a,m⟩

def InBox (r : Rect) (A M : ℝ) : Prop :=
  ((r.a0:ℝ)≤A ∧ A≤(r.a1:ℝ)) ∧ ((r.m0:ℝ)≤M ∧ M≤(r.m1:ℝ))

def Possible (a m : ℕ) : Prop :=
  let a0 := max ((a:ℚ)/144) (101/117)
  (m:ℚ)/144≤37/9-3*a0 ∧ ((m:ℚ)/144≤(37/9-a0)/3 ∨ 10/9≤((m+1:ℕ):ℚ)/144)

instance (a m : ℕ) : Decidable (Possible a m) := by unfold Possible; infer_instance

theorem fine_possible_from_actual {a m : ℕ} {A M : ℝ}
    (hBox : InBox (fineRect a m) A M)
    (hA : 101/117≤A) (hM : M≤C₀-3*A) (hgap : M≤(C₀-A)/3 ∨ 10/9≤M) :
    Possible a m := by
  have hLa : ((a:ℝ)/144)≤A := by
    simpa [fineRect,Rect.a0,Rect.q,Rat.cast_div] using hBox.1.1
  have hLm : ((m:ℝ)/144)≤M := by
    simpa [fineRect,Rect.m0,Rect.q,Rat.cast_div] using hBox.2.1
  have hHm : M≤((m+1:ℕ):ℝ)/144 := by
    simpa [fineRect,Rect.m1,Rect.q,Rat.cast_div] using hBox.2.2
  have hHi : max ((a:ℝ)/144) (101/117)≤A := max_le hLa hA
  refine ⟨?_,?_⟩
  · have H : (m:ℝ)/144≤C₀-3*max ((a:ℝ)/144) (101/117) := by linarith only [hHi,hM,hLm]
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_natCast,Rat.cast_ofNat]
    exact H
  · rcases hgap with h|h
    · left
      have H : (m:ℝ)/144≤(C₀-max ((a:ℝ)/144) (101/117))/3 := by linarith only [hHi,h,hLm]
      apply (Rat.cast_le (K:=ℝ)).mp
      simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_natCast,Rat.cast_ofNat]
      exact H
    · right
      apply (Rat.cast_le (K:=ℝ)).mp
      simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_natCast,Rat.cast_ofNat]
      exact h.trans hHm

private theorem halfFloor {x : ℝ} {k : ℕ}
    (hl : (k:ℝ)/144≤x) (hr : x≤((k+1:ℕ):ℝ)/144) :
    ((k/2:ℕ):ℝ)/72≤x ∧ x≤((k/2+1:ℕ):ℝ)/72 := by
  have h₀ : 2*(k/2)≤k := by omega
  have h₁ : k+1≤2*(k/2+1) := by omega
  have h₀' : (2:ℝ)*((k/2:ℕ):ℝ)≤(k:ℝ) := by exact_mod_cast h₀
  have h₁' : ((k+1:ℕ):ℝ)≤(2:ℝ)*((k/2+1:ℕ):ℝ) := by exact_mod_cast h₁
  constructor <;> linarith only [h₀',h₁',hl,hr]

/-- Directly reduce real central profiles to one fine lattice box and its
coarse parent. The rational possibility condition is an over-approximation,
so extra boxes in the finite proof do not constrain real profiles. -/
theorem find_central_boxes {A M : ℝ}
    (ha : 101/117≤A) (hA : A<1) (hm : 1≤M)
    (hM : M≤C₀-3*A) (hgap : M≤(C₀-A)/3 ∨ 10/9≤M) :
    ∃ a m : ℕ, 124≤a ∧ a<144 ∧ 144≤m ∧ m<220 ∧
      InBox (fineRect a m) A M ∧ InBox (coarseRect a m) A M ∧ Possible a m := by
  let a := ⌊144*A⌋₊
  let m := ⌊144*M⌋₊
  have ha0 : (0:ℝ)≤144*A := by linarith only [ha]
  have hm0 : (0:ℝ)≤144*M := by linarith only [hm]
  have hal : (a:ℝ)≤144*A := Nat.floor_le ha0
  have hah : 144*A<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have hml : (m:ℝ)≤144*M := Nat.floor_le hm0
  have hmh : 144*M<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have ha₀ : 124≤a := by
    apply Nat.le_floor
    norm_num
    linarith only [ha]
  have ha₁ : a<144 := by
    have H : (a:ℝ)<144 := by linarith only [hal,hA]
    exact_mod_cast H
  have hm₀ : 144≤m := by
    apply Nat.le_floor
    norm_num
    linarith only [hm]
  have hm₁ : m<220 := by
    have H : (m:ℝ)<220 := by linarith only [hml,hM,ha]
    exact_mod_cast H
  have hL : (a:ℝ)/144≤A := by linarith only [hal]
  have hH : A≤((a+1:ℕ):ℝ)/144 := by push_cast; linarith only [hah]
  have hLm : (m:ℝ)/144≤M := by linarith only [hml]
  have hHm : M≤((m+1:ℕ):ℝ)/144 := by push_cast; linarith only [hmh]
  have hfine : InBox (fineRect a m) A M := by
    simpa [InBox,fineRect,Rect.a0,Rect.a1,Rect.m0,Rect.m1,Rect.q,Rat.cast_div] using
      (show ((a:ℝ)/144≤A ∧ A≤((a+1:ℕ):ℝ)/144) ∧
        ((m:ℝ)/144≤M ∧ M≤((m+1:ℕ):ℝ)/144) from ⟨⟨hL,hH⟩,⟨hLm,hHm⟩⟩)
  have hcoarse : InBox (coarseRect a m) A M := by
    simpa [InBox,coarseRect,Rect.a0,Rect.a1,Rect.m0,Rect.m1,Rect.q,Rat.cast_div] using
      And.intro (halfFloor hL hH) (halfFloor hLm hHm)
  exact ⟨a,m,ha₀,ha₁,hm₀,hm₁,hfine,hcoarse,fine_possible_from_actual hfine ha hM hgap⟩

/-- These are the nine refined cells not paid by ordinary prefix rows. -/
def specialCells : List (ℕ×ℕ) :=
  [(132,149),(133,148),(133,149),(133,150),(134,147),(134,148),(134,149),(135,148),(135,149)]

end JSP000299.Certificates.CentralTyped
