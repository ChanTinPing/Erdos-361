import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_96_97_149_150 : List (Row×ℚ) := [
  (.mass 192,(1/9)),
  (.window 1 [101, 101, 101, 146],(1/12)),
  (.window 1 [0, 0, 103],(1/4)),
  (.window 0 [0, 7, 149],(1/4)),
  (.window 0 [153, 153, 153, 193, 195],(1/18)),
  (.slice 0 7 [],(1/4)),
  (.slice 96 101 [⟨(62/21),(187/63),false,1,0,0⟩],(1/4)),
  (.slice 245 249 [⟨(33/28),(43/36),false,1,0,1⟩],(1/4)),
  (.mono 146 149,(1/12)),
  (.slice 149 153 [],(1/6)),
  (.slice 192 193 [⟨(457/252),(115/63),false,1,1,0⟩],(1/9)),
  (.slice 193 194 [⟨(38/21),(457/252),false,1,1,0⟩],(1/18)),
  (.slice 249 250 [],(5/12)),
  (.early 194 195,(1/18))]

theorem cover_84_96_97_149_150 : Covered ⟨84,96,97,149,150⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_149_150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_149_150 : List (Row×ℚ) := [
  (.window 1 [0, 0, 103],(1/3)),
  (.window 0 [0, 10, 149],(1/6)),
  (.window 0 [149, 149, 149, 151, 248],(1/8)),
  (.slice 0 10 [],(1/6)),
  (.slice 97 103 [⟨(493/168),(745/252),false,1,0,0⟩],(1/6)),
  (.mono 103 107,(1/6)),
  (.slice 149 151 [],(1/8)),
  (.slice 246 249 [⟨(65/56),(149/126),false,1,0,1⟩],(13/24))]

theorem cover_84_97_98_149_150 : Covered ⟨84,97,98,149,150⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_149_150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_150_151 : List (Row×ℚ) := [
  (.window 1 [0, 0, 102],(1/3)),
  (.window 0 [0, 12, 150],(1/6)),
  (.window 0 [150, 150, 150, 150, 247],(1/8)),
  (.slice 0 12 [],(1/6)),
  (.slice 96 102 [⟨(62/21),(187/63),false,1,0,0⟩],(1/6)),
  (.mono 102 108,(1/6)),
  (.slice 246 247 [⟨(295/252),(149/126),false,1,0,1⟩],(2/3)),
  (.slice 247 250 [⟨(7/6),(295/252),false,1,0,1⟩],(13/24))]

theorem cover_84_96_97_150_151 : Covered ⟨84,96,97,150,151⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_150_151)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_151_152 : List (Row×ℚ) := [
  (.window 1 [0, 0, 101],(1/3)),
  (.window 0 [0, 9, 151],(1/6)),
  (.window 0 [146, 151, 151, 151, 248],(1/8)),
  (.slice 0 9 [],(1/6)),
  (.slice 96 101 [⟨(62/21),(187/63),false,1,0,0⟩],(1/6)),
  (.mono 101 105,(1/6)),
  (.mono 146 151,(1/8)),
  (.slice 242 247 [⟨(295/252),(25/21),false,1,0,1⟩],(1/8)),
  (.slice 247 248 [⟨(73/63),(295/252),false,1,0,1⟩],(2/3)),
  (.slice 248 250 [⟨(97/84),(73/63),false,1,0,1⟩],(13/24))]

theorem cover_84_96_97_151_152 : Covered ⟨84,96,97,151,152⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_151_152)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_146_147 : List (Row×ℚ) := [
  (.window 1 [102, 102, 102, 146],(1/8)),
  (.window 1 [0, 0, 106],(5/24)),
  (.window 0 [0, 8, 146],(7/24)),
  (.slice 0 8 [],(7/24)),
  (.slice 98 102 [⟨(35/12),(53/18),false,1,0,0⟩],(7/24)),
  (.slice 244 248 [⟨(33/28),(76/63),false,1,0,1⟩],(7/24)),
  (.mono 102 106,(1/12))]

theorem cover_84_98_99_146_147 : Covered ⟨84,98,99,146,147⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_146_147)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_147_148 : List (Row×ℚ) := [
  (.window 0 [102, 112, 143, 143],(1/38)),
  (.window 0 [144, 144, 223, 223, 223, 233],(1/152)),
  (.window 1 [101, 101, 101, 148],(13/152)),
  (.window 1 [0, 0, 105],(35/152)),
  (.window 0 [0, 7, 147],(39/152)),
  (.window 0 [11, 147, 147, 198],(1/38)),
  (.slice 0 7 [],(43/152)),
  (.slice 7 11 [],(1/38)),
  (.slice 109 112 [],(1/38)),
  (.slice 210 223 [⟨(35/24),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/38)),
  (.slice 98 101 [⟨(35/12),(53/18),false,1,0,0⟩],(39/152)),
  (.mono 102 105,(1/38)),
  (.mono 198 200,(1/38)),
  (.mono 143 144,(1/19)),
  (.mono 144 147,(5/76)),
  (.slice 147 148 [],(13/152)),
  (.slice 223 233 [],(1/152)),
  (.slice 241 242 [⟨(155/126),(26/21),false,1,0,1⟩],(1/19)),
  (.slice 242 245 [⟨(43/36),(155/126),false,1,0,1⟩],(5/76)),
  (.slice 245 248 [⟨(7/6),(43/36),false,1,0,1⟩],(3/8))]

theorem cover_84_98_99_147_148 : Covered ⟨84,98,99,147,148⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_147_148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_152_153 : List (Row×ℚ) := [
  (.mass 186,(1/3)),
  (.window 1 [0, 0, 100],(1/3)),
  (.window 0 [1, 159, 159, 186],(1/3)),
  (.slice 0 1 [],(1/3)),
  (.slice 94 100 [],(1/3)),
  (.slice 152 159 [],(2/3)),
  (.slice 252 253 [],(1))]

theorem cover_84_93_94_152_153 : Covered ⟨84,93,94,152,153⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_152_153)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_152_153 : List (Row×ℚ) := [
  (.window 1 [100, 100, 100, 146],(1/8)),
  (.window 0 [0, 0, 158],(7/24)),
  (.window 1 [0, 0, 100],(5/24)),
  (.slice 94 100 [⟨(251/84),(377/126),false,1,0,0⟩],(7/12)),
  (.mono 146 152,(1/8)),
  (.slice 152 158 [],(7/24))]

theorem cover_84_94_95_152_153 : Covered ⟨84,94,95,152,153⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_152_153)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
