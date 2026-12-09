import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

open Filter

namespace JSP000299.Certificates

/-- Join finitely many local asymptotic upper bounds without assuming the
actual data eventually stay in any single box. A bad subsequence must
visit one box infinitely often, and the inherited local upper bounds
exclude that chosen subsequence. -/
theorem eventually_of_finite_subsequence_cover {ι : Type*} [Finite ι]
    {P : ι → ℕ → Prop} {Q : ℕ → Prop}
    (cover : ∀ᶠ n in atTop, ∃ i, P i n)
    (localBound : ∀ (i : ι) (f : ℕ→ℕ), StrictMono f →
      (∀ᶠ k in atTop, P i (f k)) → ∀ᶠ k in atTop, Q (f k)) :
    ∀ᶠ n in atTop, Q n := by
  classical
  by_contra h
  have hbad : ∃ᶠ n in atTop, ∃ i, P i n ∧ ¬Q n :=
    ((not_eventually.mp h).and_eventually cover).mono (by
      rintro n ⟨hQ, i, hP⟩
      exact ⟨i,hP,hQ⟩)
  obtain ⟨i,hi⟩ := Filter.frequently_exists.mp hbad
  obtain ⟨f,hf,hs⟩ := extraction_of_frequently_atTop hi
  have hQ := localBound i f hf (Eventually.of_forall (fun k => (hs k).1))
  have hFalse : ∀ᶠ _ in (atTop : Filter ℕ), False :=
    hQ.mono (fun k hk => (hs k).2 hk)
  exact Filter.frequently_false _ hFalse.frequently

end JSP000299.Certificates
