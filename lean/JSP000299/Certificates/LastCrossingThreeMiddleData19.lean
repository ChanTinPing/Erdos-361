import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_95_96_148_149 : List (Row×ℚ) := [
  (.window 1 [0, 0, 104],(1/4)),
  (.window 0 [97, 148, 148, 148],(1/25)),
  (.window 0 [0, 9, 148],(1/4)),
  (.window 0 [146, 155, 155, 196, 196],(1/50)),
  (.window 1 [98, 102, 102, 148],(7/100)),
  (.slice 0 9 [],(1/4)),
  (.slice 95 97 [⟨(499/168),(751/252),false,1,0,0⟩],(1/4)),
  (.slice 97 98 [],(21/100)),
  (.slice 98 102 [],(7/50)),
  (.mono 146 148,(1/50)),
  (.slice 148 155 [],(1/25)),
  (.slice 241 243 [⟨(307/252),(103/84),false,1,0,1⟩],(1/50)),
  (.slice 243 246 [⟨(29/24),(307/252),false,1,0,1⟩],(39/100)),
  (.slice 246 250 [],(23/50)),
  (.slice 250 251 [],(16/25)),
  (.early 192 196,(1/25))]

theorem cover_84_95_96_148_149 : Covered ⟨84,95,96,148,149⟩ :=
  covers_of_list (D:=251) (target:=true) (xs:=data_cover_84_95_96_148_149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_146_147 : List (Row×ℚ) := [
  (.window 0 [0, 95, 95],(1/9)),
  (.window 1 [0, 0, 106],(7/27)),
  (.window 0 [0, 10, 146],(5/27)),
  (.window 0 [145, 153, 153, 198, 198],(1/9)),
  (.slice 0 10 [],(5/27)),
  (.mono 95 96,(2/9)),
  (.slice 96 106 [⟨(62/21),(187/63),false,1,0,0⟩],(2/27)),
  (.mono 145 146,(1/9)),
  (.slice 146 153 [],(2/9)),
  (.slice 191 194 [⟨(38/21),(463/252),false,1,1,0⟩],(2/9)),
  (.slice 241 242 [⟨(155/126),(313/252),false,1,0,1⟩],(1/9)),
  (.slice 242 249 [⟨(17/14),(155/126),false,1,0,1⟩],(8/27)),
  (.slice 249 250 [],(14/27)),
  (.early 194 198,(2/9))]

theorem cover_84_96_97_146_147 : Covered ⟨84,96,97,146,147⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_146_147)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_146_147 : List (Row×ℚ) := [
  (.window 0 [99, 114, 144, 144],(1/26)),
  (.window 0 [151, 152, 222, 222, 222, 222],(1/104)),
  (.window 1 [103, 103, 103, 143],(7/104)),
  (.window 1 [0, 0, 106],(25/104)),
  (.window 0 [0, 9, 146],(25/104)),
  (.window 0 [11, 146, 146, 198],(1/26)),
  (.slice 0 9 [],(29/104)),
  (.slice 9 11 [],(1/26)),
  (.slice 108 114 [],(1/26)),
  (.slice 211 222 [⟨(185/126),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/26)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(25/104)),
  (.slice 99 103 [],(21/104)),
  (.mono 143 144,(7/104)),
  (.mono 144 146,(15/104)),
  (.slice 146 151 [],(1/52)),
  (.slice 151 152 [],(1/104)),
  (.slice 241 243 [⟨(307/252),(313/252),false,1,0,1⟩],(1/13)),
  (.slice 243 248 [⟨(67/56),(307/252),false,1,0,1⟩],(41/104)),
  (.slice 248 249 [],(21/52)),
  (.early 196 198,(1/26))]

theorem cover_84_97_98_146_147 : Covered ⟨84,97,98,146,147⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_146_147)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_147_148 : List (Row×ℚ) := [
  (.window 0 [0, 95, 95],(1/9)),
  (.window 1 [0, 0, 105],(7/27)),
  (.window 0 [0, 9, 147],(5/27)),
  (.window 0 [147, 153, 153, 197, 197],(1/9)),
  (.slice 0 9 [],(5/27)),
  (.mono 95 96,(2/9)),
  (.slice 96 105 [⟨(62/21),(187/63),false,1,0,0⟩],(2/27)),
  (.slice 147 153 [],(2/9)),
  (.slice 191 194 [⟨(38/21),(463/252),false,1,1,0⟩],(2/9)),
  (.slice 243 249 [⟨(101/84),(307/252),false,1,0,1⟩],(8/27)),
  (.slice 249 250 [],(14/27)),
  (.early 194 197,(2/9))]

theorem cover_84_96_97_147_148 : Covered ⟨84,96,97,147,148⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_147_148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_148_149 : List (Row×ℚ) := [
  (.window 1 [102, 102, 102, 144],(1/12)),
  (.window 1 [0, 0, 104],(1/4)),
  (.window 0 [0, 8, 148],(1/4)),
  (.window 0 [148, 148, 153, 153, 245],(1/24)),
  (.slice 0 8 [],(1/4)),
  (.slice 96 102 [⟨(62/21),(187/63),false,1,0,0⟩],(1/4)),
  (.mono 144 148,(1/12)),
  (.slice 148 153 [],(1/12)),
  (.slice 244 245 [⟨(43/36),(76/63),false,1,0,1⟩],(1/3)),
  (.slice 245 249 [⟨(25/21),(43/36),false,1,0,1⟩],(7/24)),
  (.slice 249 250 [],(3/8))]

theorem cover_84_96_97_148_149 : Covered ⟨84,96,97,148,149⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_148_149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_147_148 : List (Row×ℚ) := [
  (.window 0 [99, 114, 144, 144],(1/26)),
  (.window 0 [151, 152, 222, 222, 222, 222],(1/104)),
  (.window 1 [102, 102, 102, 145],(7/104)),
  (.window 1 [0, 0, 105],(25/104)),
  (.window 0 [0, 11, 147],(25/104)),
  (.window 0 [11, 147, 147, 197],(1/26)),
  (.slice 0 11 [],(29/104)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(25/104)),
  (.slice 99 102 [],(21/104)),
  (.mono 105 108,(25/104)),
  (.slice 108 114 [],(1/26)),
  (.slice 211 222 [⟨(185/126),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/26)),
  (.mono 144 145,(1/13)),
  (.mono 145 147,(15/104)),
  (.slice 147 151 [],(1/52)),
  (.slice 151 152 [],(1/104)),
  (.slice 241 244 [⟨(76/63),(26/21),false,1,0,1⟩],(1/13)),
  (.slice 244 248 [⟨(199/168),(76/63),false,1,0,1⟩],(41/104)),
  (.slice 248 249 [],(21/52)),
  (.early 196 197,(1/26))]

theorem cover_84_97_98_147_148 : Covered ⟨84,97,98,147,148⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_147_148)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_148_149 : List (Row×ℚ) := [
  (.window 1 [101, 101, 101, 147],(1/8)),
  (.window 1 [0, 0, 104],(5/24)),
  (.window 0 [0, 7, 148],(7/24)),
  (.slice 0 7 [],(7/24)),
  (.slice 97 101 [⟨(493/168),(745/252),false,1,0,0⟩],(7/24)),
  (.slice 245 249 [⟨(197/168),(43/36),false,1,0,1⟩],(7/24)),
  (.mono 101 104,(1/12)),
  (.mono 147 148,(1/8))]

theorem cover_84_97_98_148_149 : Covered ⟨84,97,98,148,149⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_148_149)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_149_150 : List (Row×ℚ) := [
  (.mass 186,(7/2)),
  (.window 0 [0, 0, 159],(1/2)),
  (.window 0 [93, 182, 185, 195, 195],(1)),
  (.mono 159 182,(1/2)),
  (.mono 182 185,(3/2)),
  (.mono 185 186,(5/2)),
  (.slice 186 188 [],(2)),
  (.slice 252 253 [],(1/2)),
  (.early 188 195,(2))]

theorem cover_84_93_94_149_150 : Covered ⟨84,93,94,149,150⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_149_150)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
