import JSP000299.KneserApery
import JSP000299.AperyBand

namespace JSP000299

/-- A finite Apéry row may be made strictly admissible by shortening one
threshold. Restoring that threshold costs at most its explicit shortening.
This is also the finite input for closed row inequalities after taking limits. -/
theorem apery_row_cardinality_bound_with_slack (S : AddSubmonoid ℕ)
    {a : ℕ} [NeZero a] (n K T d : ℕ) (Ts : List ℕ)
    (ha : a ∈ S) (hn : n ∉ S) (hd : d ≤ T)
    (hbudget : ((T - d) :: Ts).sum < n + a) (hlen : 2 ≤ Ts.length + 1)
    (hdiv : ∀ v : ℕ, 0 < v → v ≤ K → v ∣ n) :
    ((T :: Ts).map (fun t => (aperyPrefix S a t).card)).sum ≤
      a + ((T :: Ts).length - 2) * (a / (K + 1)) + d := by
  have h := apery_row_cardinality_bound S n K ((T-d) :: Ts) ha hn hbudget
    (by simpa only [List.length_cons] using hlen) hdiv
  have hp := aperyPrefix_card_le_add_capdiff S a T (T-d)
  have hwd : T - (T - d) = d := by omega
  rw [hwd] at hp
  simp only [List.map_cons, List.sum_cons, List.length_cons] at h ⊢
  omega

end JSP000299
