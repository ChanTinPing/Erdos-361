import JSP000299.Certificates.AffineDual

namespace JSP000299.Certificates

variable {n : ℕ}

noncomputable def threshold (β : ℝ) (i : Fin n) : ℝ :=
  37 / 9 - (i.val : ℝ) * β / 4

def WindowRule (β : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ I : List (Fin n), 2 ≤ I.length →
    (I.map (threshold β)).sum ≤ 28 / 3 + β → (I.map x).sum ≤ β

/-- If a tuple spends no more than the physical threshold of a particular
Apéry sublevel, Kneser bounds its total size by that sublevel's size. -/
def SublevelRule (β : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ (I : List (Fin n)) (j : Fin n), 2 ≤ I.length →
    (I.map (threshold β)).sum ≤ threshold β j → (I.map x).sum ≤ x j

/-- Limit-form endpoint budget from excluding a repeated k-fold sum equal to
the shifted target n−ja. The maximum also applies when the shifted target
is nonpositive, since then the second term exceeds the ordinary span. -/
def EndpointRule (β : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (j k : ℕ), 3 ≤ k →
    x i ≤ max (((28 : ℝ) / 3 - (j : ℝ) * β) / (k : ℝ) - β)
      (threshold β i - ((28 : ℝ) / 3 - (j : ℝ) * β) / (k : ℝ))

/-- The primitive limiting rules needed by the actual support of the 40
outer 37/84 four-layer cells. The unused possible phase rows of the original
search tool need not be assumed by this verification interface. -/
structure QuarterWindowProfile (β : ℝ) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  periodCap : ∀ i, x i ≤ β
  mono : Antitone x
  spanCap : ∀ i, x i + ((i.val : ℝ) / 4 + 1) * β ≤ 37 / 9
  window : WindowRule β x
  sublevel : SublevelRule β x
  endpoint : EndpointRule β x

end JSP000299.Certificates
