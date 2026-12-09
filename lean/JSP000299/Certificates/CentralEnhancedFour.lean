import JSP000299.Certificates.CentralEnhancedRealization
import JSP000299.Certificates.CentralEnhancedA133M148
import JSP000299.Certificates.CentralEnhancedA133M149
import JSP000299.Certificates.CentralEnhancedA133M150
import JSP000299.Certificates.CentralEnhancedA134M147
import JSP000299.Certificates.CentralSparseLevGeometry

open Filter Topology
namespace JSP000299.Certificates.CentralEnhanced
open CentralTyped

local notation "C₀" => ((37:ℝ)/9)
local notation "N₀" => ((28:ℝ)/3)

def InFour (i j : ℕ) : Prop :=
  (i=133 ∧ (j=148 ∨ j=149 ∨ j=150)) ∨ (i=134 ∧ j=147)

theorem checkedFour {i j : ℕ} (h : InFour i j) : Covered ⟨144,i,j⟩ := by
  rcases h with (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩)
  · exact checkedA133M148
  · exact checkedA133M149
  · exact checkedA133M150
  · exact checkedA134M147

theorem admissibleFour {i j : ℕ} (h : InFour i j) : RectAdmissible ⟨144,i,j⟩ := by
  rcases h with (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem four_no_excess_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ} {i j : ℕ}
    (h : InFour i j)
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ→ℕ) {A M : ℝ}
    (haBox : (i:ℝ)/144≤A ∧ A≤((i:ℝ)+1)/144)
    (hmBox : (j:ℝ)/144≤M ∧ M≤((j:ℝ)+1)/144)
    (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop,n k∉S k)
    (hdeep : ∀ d : ℕ,0<d→∀ᶠ k in atTop,d∣n k)
    (hamem : ∀ᶠ k in atTop,a k∈S k)
    (hmmem : ∀ᶠ k in atTop,m k∈S k)
    (hmin : ∀ᶠ k in atTop,∀ x,x∈S k→0<x→a k≤x)
    (hmax : ∀ᶠ k in atTop,m k≤centralEarlyCap scale a k ∧
      ∀ x,x∈S k→x≤centralEarlyCap scale a k→x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M)) : False := by
  apply no_excess_realized (checkedFour h) (admissibleFour h) p n a m _ _ hex
    hn hdeep hamem hmmem hmin hmax hN ha hm
  · simpa [Rect.a0,Rect.a1,Rect.q] using haBox
  · simpa [Rect.m0,Rect.m1,Rect.q] using hmBox

/-- The one central child pruned by the universal rank-one lower bound
on its least generator. It never enters the numerical enhanced rows. -/
theorem excluded_132_149_no_excess_realized
    {S : ℕ→AddSubmonoid ℕ} {scale : ℕ→ℝ} {F : ℝ→ℝ}
    (p : JSP000299.RealizedPrefixLimit S scale F) (n a m : ℕ→ℕ) {A M : ℝ}
    (haBox : 132/144≤A ∧ A≤133/144) (hmBox : 149/144≤M ∧ M≤150/144)
    (hex : 1<F C₀)
    (hn : ∀ᶠ k in atTop,n k∉S k)
    (hdeep : ∀ d : ℕ,0<d→∀ᶠ k in atTop,d∣n k)
    (hamem : ∀ᶠ k in atTop,a k∈S k)
    (hmmem : ∀ᶠ k in atTop,m k∈S k)
    (hmin : ∀ᶠ k in atTop,∀ x,x∈S k→0<x→a k≤x)
    (hmax : ∀ᶠ k in atTop,m k≤centralEarlyCap scale a k ∧
      ∀ x,x∈S k→x≤centralEarlyCap scale a k→x≤m k)
    (hN : Tendsto (fun k => (n k:ℝ)/scale k) atTop (𝓝 N₀))
    (ha : Tendsto (fun k => (a k:ℝ)/scale k) atTop (𝓝 A))
    (hm : Tendsto (fun k => (m k:ℝ)/scale k) atTop (𝓝 M)) : False := by
  obtain ⟨_,_,_,hA,_⟩ := central_sparse_rankOne_from_excess p a m n
    (by linarith only [haBox.1]) (by linarith only [haBox.2])
    (by linarith only [hmBox.1]) hmBox.2 hex ha hm hN hn hdeep hamem hmmem hmin hmax
  linarith only [haBox.2,hA]

#print axioms four_no_excess_realized
#print axioms excluded_132_149_no_excess_realized
end JSP000299.Certificates.CentralEnhanced
