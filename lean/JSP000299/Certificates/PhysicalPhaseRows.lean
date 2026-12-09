import JSP000299.Certificates.ActualPhaseProfile
import JSP000299.Certificates.FastSparseBlocks

open scoped BigOperators

namespace JSP000299.Certificates

/-- Small typed descriptors for all physical inequalities in the original
aligned-phase proof. They carry the genuine indices, not an arbitrary LP row. -/
inductive PhysicalPhaseRow (n Q : ℕ) where
  | mono (i j : Fin n)
  | slope (i j : Fin n)
  | period (i : Fin n)
  | span (i : Fin n)
  | window (I : List (Fin n))
  | sublevel (I : List (Fin n)) (j : Fin n)
  | endpointLow (i : Fin n) (j k : ℕ)
  | endpointHigh (i : Fin n) (j k : ℕ)
  | phase (u d K : ℕ) (bound : u+d+Q*(K-1)<n)

namespace PhysicalPhaseRow

variable {n Q : ℕ}

private theorem phase_pos {u d K : ℕ} (bound : u+d+Q*(K-1)<n) (j : Fin K) :
    u+Q*j.val<n ∧ u+d+Q*j.val<n := by
  have hj : j.val≤K-1 := by have hw := j.isLt; omega
  have hmul := Nat.mul_le_mul_left Q hj
  omega

def terms : PhysicalPhaseRow n Q→SparseTerms n
  | .mono i j => [(j,1),(i,-1)]
  | .slope i j => [(i,1),(j,-1)]
  | .period i | .span i | .endpointLow i _ _ | .endpointHigh i _ _ => [(i,1)]
  | .window I => I.map (fun i => (i,1))
  | .sublevel I j => (I.map (fun i => (i,1)))++[(j,-1)]
  | .phase u d K bound =>
      (List.finRange K).flatMap (fun j =>
        [(⟨u+Q*j.val,(phase_pos bound j).1⟩,1),
         (⟨u+d+Q*j.val,(phase_pos bound j).2⟩,-1)])

def slopeQ (r : PhysicalPhaseRow n Q) : ℚ :=
  match r with
  | .mono .. | .sublevel .. => 0
  | .slope i j => -((j.val:ℚ)-i.val)/(Q:ℚ)
  | .period _ | .window _ => -1
  | .span i => (i.val:ℚ)/(Q:ℚ)+1
  | .endpointLow _ j k => (j:ℚ)/k+1
  | .endpointHigh i j k => (i.val:ℚ)/(Q:ℚ)-(j:ℚ)/k
  | .phase _ d _ _ => -(d:ℚ)/(Q:ℚ)

def rhs (r : PhysicalPhaseRow n Q) : ℚ :=
  match r with
  | .span _ => 37/9
  | .endpointLow _ _ k => (28:ℚ)/(3*k)
  | .endpointHigh _ _ k => 37/9-(28:ℚ)/(3*k)
  | _ => 0

def spends (I : List (Fin n)) (b : ℚ) : ℚ :=
  (I.map (fun i => 37/9-(i.val:ℚ)*b/(Q:ℚ))).sum

def topQ (i : Fin n) (b : ℚ) : ℚ := 37/9-(i.val:ℚ)*b/(Q:ℚ)
def endLow (j k : ℕ) (b : ℚ) : ℚ := (28/3-(j:ℚ)*b)/(k:ℚ)-b
def endHigh (i : Fin n) (j k : ℕ) (b : ℚ) : ℚ := topQ (Q:=Q) i b-(28/3-(j:ℚ)*b)/(k:ℚ)

def Valid (lo hi : ℚ) : PhysicalPhaseRow n Q→Prop
  | .mono i j | .slope i j => i≤j
  | .period _ | .span _ | .phase .. => True
  | .window I => spends (Q:=Q) I lo≤28/3+lo ∧ spends (Q:=Q) I hi≤28/3+hi
  | .sublevel I j =>
      spends (Q:=Q) I lo≤topQ (Q:=Q) j lo ∧ spends (Q:=Q) I hi≤topQ (Q:=Q) j hi
  | .endpointLow i j k => 2≤k ∧ endHigh (Q:=Q) i j k lo≤endLow j k lo ∧
                      endHigh (Q:=Q) i j k hi≤endLow j k hi
  | .endpointHigh i j k => 2≤k ∧ endLow j k lo≤endHigh (Q:=Q) i j k lo ∧
                       endLow j k hi≤endHigh (Q:=Q) i j k hi

instance (lo hi : ℚ) (r : PhysicalPhaseRow n Q) : Decidable (r.Valid lo hi) := by
  cases r <;> unfold Valid <;> infer_instance

private theorem map_terms_value (I : List (Fin n)) (x : Fin n→ℝ) :
    SparseTerms.value x (I.map (fun i => (i,(1:ℚ))))=(I.map x).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.map_cons,SparseTerms.value,Rat.cast_one,one_mul,ih,List.sum_cons]

private theorem value_append (l r : SparseTerms n) (x : Fin n→ℝ) :
    SparseTerms.value x (l++r)=SparseTerms.value x l+SparseTerms.value x r := by
  induction l with
  | nil => simp [SparseTerms.value]
  | cons a l ih =>
    rcases a with ⟨i,c⟩
    simp [SparseTerms.value,ih,add_assoc]

private theorem value_flatMap {ι : Type*} (l : List ι) (p : ι→SparseTerms n) (x : Fin n→ℝ) :
    SparseTerms.value x (l.flatMap p)=(l.map (fun i => SparseTerms.value x (p i))).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.flatMap_cons,value_append,ih]

private theorem spend_real (I : List (Fin n)) (β : ℝ) :
    (I.map (fun i => phaseTime (37/9) β Q i.val)).sum =
      (I.length:ℝ)*(37/9)+(-((I.map Fin.val).sum:ℝ)/(Q:ℝ))*β := by
  induction I with
  | nil => simp
  | cons j I ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add] at ⊢
    rw [ih]
    unfold phaseTime
    ring

private theorem spend_cast (I : List (Fin n)) (b : ℚ) :
    ((spends (Q:=Q) I b:ℚ):ℝ)=(I.map (fun i => phaseTime (37/9) (b:ℝ) Q i.val)).sum := by
  induction I with
  | nil => simp [spends]
  | cons j I ih =>
    change ((37/9-(j.val:ℚ)*b/(Q:ℚ)+spends (Q:=Q) I b:ℚ):ℝ)=_
    rw [Rat.cast_add,ih]
    norm_num [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,phaseTime]

private theorem linear_dominance {lo hi β a b c d : ℝ} (hlo : lo≤β) (hhi : β≤hi)
    (h₀ : a+b*lo≤c+d*lo) (h₁ : a+b*hi≤c+d*hi) : a+b*β≤c+d*β := by
  rcases le_total b d with h|h
  · have H := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr h)
    nlinarith only [H,h₀]
  · have H := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr h)
    nlinarith only [H,h₁]

theorem real_valid (r : PhysicalPhaseRow n Q) {lo hi : ℚ} (hv : r.Valid lo hi)
    {β : ℝ} {z : ℕ→ℝ} (hlo : (lo:ℝ)≤β) (hhi : β≤(hi:ℝ))
    (p : TruePhaseProfile (28/3) (37/9) β Q z)
    (ht : ∀ i : Fin n, β≤phaseTime (37/9) β Q i.val)
    (hp : 0≤β) :
    SparseTerms.value (z ∘ Fin.val) r.terms+(r.slopeQ:ℝ)*β≤(r.rhs:ℝ) := by
  have tN (I : List (Fin n)) : ∀ j∈I.map Fin.val, 0≤phaseTime (37/9) β Q j := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact hp.trans (ht i)
  cases r with
  | mono i j =>
    have h := p.anti (show i.val≤j.val from hv)
    simpa [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,sub_eq_add_neg] using sub_nonpos.mpr h
  | slope i j =>
    have h := p.slope i.val j.val (show i.val≤j.val from hv)
    simp only [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,Rat.cast_one,Rat.cast_neg,
      Rat.cast_zero,one_mul,neg_one_mul,add_zero,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
    have eq : -((j.val:ℝ)-i.val)/(Q:ℝ)*β=-(((j.val:ℝ)-i.val)*β/(Q:ℝ)) := by ring
    rw [eq]
    linarith only [h]
  | period i =>
    simp [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def]
    nlinarith only [p.period i.val]
  | span i =>
    simp [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,phaseTime]
    have h := p.span i.val (ht i)
    unfold phaseTime at h
    nlinarith only [h,show (i.val:ℝ)*β/(Q:ℝ)=(i.val:ℝ)/(Q:ℝ)*β by ring]
  | window I =>
    have vh : spends (Q:=Q) I lo≤28/3+lo ∧ spends (Q:=Q) I hi≤28/3+hi := hv
    have hl : (I.map (fun i : Fin n => phaseTime (37/9) (lo:ℝ) Q i.val)).sum≤28/3+(lo:ℝ) := by
      rw [←spend_cast]
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) vh.1
    have hr : (I.map (fun i : Fin n => phaseTime (37/9) (hi:ℝ) Q i.val)).sum≤28/3+(hi:ℝ) := by
      rw [←spend_cast]
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using Rat.cast_mono (K:=ℝ) vh.2
    rw [spend_real] at hl hr
    have hb := linear_dominance (a:=(I.length:ℝ)*(37/9))
      (b:=-((I.map Fin.val).sum:ℝ)/(Q:ℝ)) (c:=28/3) (d:=1) hlo hhi
      (by simpa only [one_mul] using hl) (by simpa only [one_mul] using hr)
    have hsp : (((I.map Fin.val).map (phaseTime (37/9) β Q)).sum)≤28/3+β := by
      rw [List.map_map]
      change (I.map (fun i => phaseTime (37/9) β Q i.val)).sum≤_
      rw [spend_real]
      simpa only [one_mul] using hb
    have H : (I.map (z ∘ Fin.val)).sum≤β := by
      simpa only [List.map_map] using p.window (I.map Fin.val) (tN I) hsp
    simp only [terms,map_terms_value,slopeQ,rhs,Rat.cast_neg,Rat.cast_one,Rat.cast_zero,neg_one_mul]
    simpa only [sub_eq_add_neg,Function.comp_def] using sub_nonpos.mpr H
  | sublevel I j =>
    have vh : spends (Q:=Q) I lo≤topQ (Q:=Q) j lo ∧ spends (Q:=Q) I hi≤topQ (Q:=Q) j hi := hv
    have hl : (I.map (fun i : Fin n => phaseTime (37/9) (lo:ℝ) Q i.val)).sum≤phaseTime (37/9) (lo:ℝ) Q j.val := by
      rw [←spend_cast]
      have hh := Rat.cast_mono (K:=ℝ) vh.1
      simpa [topQ,phaseTime,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] using hh
    have hr : (I.map (fun i : Fin n => phaseTime (37/9) (hi:ℝ) Q i.val)).sum≤phaseTime (37/9) (hi:ℝ) Q j.val := by
      rw [←spend_cast]
      have hh := Rat.cast_mono (K:=ℝ) vh.2
      simpa [topQ,phaseTime,Rat.cast_sub,Rat.cast_mul,Rat.cast_div] using hh
    have tline (b : ℝ) : phaseTime (37/9) b Q j.val=37/9+(-(j.val:ℝ)/(Q:ℝ))*b := by
      unfold phaseTime
      ring
    rw [spend_real,tline] at hl hr
    have hb := linear_dominance hlo hhi hl hr
    have hsp : (((I.map Fin.val).map (phaseTime (37/9) β Q)).sum)≤phaseTime (37/9) β Q j.val := by
      rw [List.map_map]
      change (I.map (fun i => phaseTime (37/9) β Q i.val)).sum≤_
      rwa [spend_real,tline]
    have H : (I.map (z ∘ Fin.val)).sum≤z j.val := by
      simpa only [List.map_map] using p.sublevel (I.map Fin.val) j.val (tN I) (hp.trans (ht j)) hsp
    simp only [terms,value_append,map_terms_value,SparseTerms.value,slopeQ,rhs,Rat.cast_neg,
      Rat.cast_one,Rat.cast_zero,neg_one_mul,add_zero,zero_mul,Function.comp_def]
    simpa only [sub_eq_add_neg,Function.comp_def] using sub_nonpos.mpr H
  | endpointLow i j k =>
    have hv' : 2≤k ∧ endHigh (Q:=Q) i j k lo≤endLow j k lo ∧ endHigh (Q:=Q) i j k hi≤endLow j k hi := hv
    have he (b : ℚ) : ((endHigh (Q:=Q) i j k b:ℚ):ℝ)=
      (37/9-(28:ℝ)/(3*k))+((j:ℝ)/k-(i.val:ℝ)/(Q:ℝ))*(b:ℝ) := by
      norm_num [endHigh,topQ,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]
      ring
    have hL (b : ℚ) : ((endLow j k b:ℚ):ℝ)= (28:ℝ)/(3*k)+(-(j:ℝ)/k-1)*(b:ℝ) := by
      norm_num [endLow,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]
      ring
    have H0 : ((endHigh (Q:=Q) i j k lo:ℚ):ℝ)≤((endLow j k lo:ℚ):ℝ) := by exact_mod_cast hv'.2.1
    have H1 : ((endHigh (Q:=Q) i j k hi:ℚ):ℝ)≤((endLow j k hi:ℚ):ℝ) := by exact_mod_cast hv'.2.2
    rw [he,hL] at H0 H1
    have h := linear_dominance hlo hhi H0 H1
    have h' := p.endpoint i.val j k (ht i) hv'.1
    rw [max_eq_left] at h'
    · norm_num [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,Rat.cast_mul,Rat.cast_div,Rat.cast_add]
      nlinarith only [h',show ((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)-β =
        (28:ℝ)/(3*k)-((j:ℝ)/k+1)*β by ring]
    · unfold phaseTime
      nlinarith only [h,show 37/9-(i.val:ℝ)*β/(Q:ℝ)-((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)=
        (37/9-(28:ℝ)/(3*k))+((j:ℝ)/k-(i.val:ℝ)/(Q:ℝ))*β by ring,
        show ((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)-β=(28:ℝ)/(3*k)+(-(j:ℝ)/k-1)*β by ring]
  | endpointHigh i j k =>
    have hv' : 2≤k ∧ endLow j k lo≤endHigh (Q:=Q) i j k lo ∧ endLow j k hi≤endHigh (Q:=Q) i j k hi := hv
    have he (b : ℚ) : ((endHigh (Q:=Q) i j k b:ℚ):ℝ)=
      (37/9-(28:ℝ)/(3*k))+((j:ℝ)/k-(i.val:ℝ)/(Q:ℝ))*(b:ℝ) := by
      norm_num [endHigh,topQ,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]
      ring
    have hL (b : ℚ) : ((endLow j k b:ℚ):ℝ)= (28:ℝ)/(3*k)+(-(j:ℝ)/k-1)*(b:ℝ) := by
      norm_num [endLow,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]
      ring
    have H0 : ((endLow j k lo:ℚ):ℝ)≤((endHigh (Q:=Q) i j k lo:ℚ):ℝ) := by exact_mod_cast hv'.2.1
    have H1 : ((endLow j k hi:ℚ):ℝ)≤((endHigh (Q:=Q) i j k hi:ℚ):ℝ) := by exact_mod_cast hv'.2.2
    rw [he,hL] at H0 H1
    have h := linear_dominance hlo hhi H0 H1
    have h' := p.endpoint i.val j k (ht i) hv'.1
    rw [max_eq_right] at h'
    · unfold phaseTime at h'
      norm_num [terms,SparseTerms.value,slopeQ,rhs,Function.comp_def,Rat.cast_mul,Rat.cast_div,Rat.cast_sub]
      nlinarith only [h',show 37/9-(i.val:ℝ)*β/(Q:ℝ)-((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)=
        (37/9-(28:ℝ)/(3*k))+((j:ℝ)/k-(i.val:ℝ)/(Q:ℝ))*β by ring]
    · unfold phaseTime
      nlinarith only [h,show 37/9-(i.val:ℝ)*β/(Q:ℝ)-((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)=
        (37/9-(28:ℝ)/(3*k))+((j:ℝ)/k-(i.val:ℝ)/(Q:ℝ))*β by ring,
        show ((28:ℝ)/3-(j:ℝ)*β)/(k:ℝ)-β=(28:ℝ)/(3*k)+(-(j:ℝ)/k-1)*β by ring]
  | phase u d K bound =>
    have H := p.phase u d (Finset.range K) K (fun _ hi => hi)
    have he : (∑ j : Fin K, (z (u+Q*j.val)-z ((u+d)+Q*j.val))) =
        ∑ j∈Finset.range K, (z (u+Q*j)-z ((u+d)+Q*j)) :=
      Fin.sum_univ_eq_sum_range (fun j => z (u+Q*j)-z ((u+d)+Q*j)) K
    rw [←he,Finset.sum_sub_distrib] at H
    simp only [terms,value_flatMap,SparseTerms.value,Function.comp_def,Rat.cast_one,Rat.cast_neg,
      one_mul,neg_one_mul,add_zero,←sub_eq_add_neg]
    rw [←List.ofFn_eq_map,List.sum_ofFn]
    norm_num [slopeQ,rhs,Rat.cast_div,Rat.cast_neg]
    have eq : -(d:ℝ)/(Q:ℝ)*β=-((d:ℝ)*β/(Q:ℝ)) := by ring
    rw [eq]
    linarith only [H]

end PhysicalPhaseRow
end JSP000299.Certificates
