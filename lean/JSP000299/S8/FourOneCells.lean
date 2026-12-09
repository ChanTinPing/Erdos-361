import JSP000299.S8.FourOneCells0
import JSP000299.S8.FourOneCells1
import JSP000299.S8.FourOneCells2

namespace JSP000299.S8
open Certificates

theorem four_one_finish {F : ℝ→ℝ} {A : ℝ}
    (q : NormalizedEarlyProfile F A targetR (capR-3*A) (F (capR-3*A)))
    (hG : q.g=1) (hK : q.k=1) (hA0 : 251/252≤A) (hA1 : A≤225/217)
    (hW : 1-9*A/10<F (capR-3*A)) (hB : q.B≤8/7-A/35)
    (hOffset : q.offset≤(2/7)*(1-9*A/10)) (hT : TrueAperyModulus F targetR A)
    (hz : ∀ t≤A,F t=0) : F capR≤1 := by
  by_cases h0 : A≤(10481/10416:ℝ)
  · exact four_one_cell0 q hG hK hA0 hA1 hW hB hOffset hT hz hA0 h0
  by_cases h1 : A≤(63205/62496:ℝ)
  · exact four_one_cell1 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h0).le h1
  by_cases h2 : A≤(14081/13888:ℝ)
  · exact four_one_cell2 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h1).le h2
  by_cases h3 : A≤(15881/15624:ℝ)
  · exact four_one_cell3 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h2).le h3
  by_cases h4 : A≤(12115/11904:ℝ)
  · exact four_one_cell4 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h3).le h4
  by_cases h5 : A≤(127367/124992:ℝ)
  · exact four_one_cell5 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h4).le h5
  by_cases h6 : A≤(56643/55552:ℝ)
  · exact four_one_cell6 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h5).le h6
  by_cases h7 : A≤(255053/249984:ℝ)
  · exact four_one_cell7 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h6).le h7
  by_cases h8 : A≤(21281/20832:ℝ)
  · exact four_one_cell8 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h7).le h8
  by_cases h9 : A≤(4583/4464:ℝ)
  · exact four_one_cell9 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h8).le h9
  by_cases h10 : A≤(64481/62496:ℝ)
  · exact four_one_cell10 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h9).le h10
  exact four_one_cell11 q hG hK hA0 hA1 hW hB hOffset hT hz (lt_of_not_ge h10).le hA1

end JSP000299.S8
