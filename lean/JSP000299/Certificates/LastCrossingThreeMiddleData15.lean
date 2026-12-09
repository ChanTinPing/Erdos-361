import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_96_97_144_145 : List (Row×ℚ) := [
  (.window 0 [98, 98, 153, 153],(1/10)),
  (.window 0 [0, 0, 156],(1/5)),
  (.window 0 [4, 98, 200, 200],(1/5)),
  (.window 1 [5, 11, 105],(1/5)),
  (.slice 0 4 [],(3/5)),
  (.slice 4 5 [],(2/5)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(2/5)),
  (.slice 249 250 [],(2/5)),
  (.slice 5 11 [],(1/5)),
  (.slice 100 105 [],(1/5)),
  (.slice 149 153 [],(1/5)),
  (.slice 155 156 [],(1/5)),
  (.early 194 200,(2/5))]

theorem cover_84_96_97_144_145 : Covered ⟨84,96,97,144,145⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_144_145)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_145_146 : List (Row×ℚ) := [
  (.window 0 [98, 98, 153, 153],(1/14)),
  (.window 1 [0, 0, 107],(2/7)),
  (.window 0 [0, 11, 145],(3/14)),
  (.window 0 [143, 153, 153, 199, 199],(1/14)),
  (.slice 0 11 [],(3/14)),
  (.slice 96 98 [⟨(62/21),(187/63),false,1,0,0⟩],(3/14)),
  (.slice 98 107 [],(1/14)),
  (.slice 239 241 [⟨(313/252),(53/42),false,1,0,1⟩],(1/14)),
  (.mono 143 145,(1/14)),
  (.slice 145 153 [],(2/7)),
  (.slice 241 249 [⟨(103/84),(313/252),false,1,0,1⟩],(2/7)),
  (.slice 249 250 [],(4/7)),
  (.early 194 199,(1/7))]

theorem cover_84_96_97_145_146 : Covered ⟨84,96,97,145,146⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_145_146)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_144_145 : List (Row×ℚ) := [
  (.window 0 [0, 95, 95],(1/17)),
  (.window 1 [105, 105, 105, 139],(1/17)),
  (.window 1 [0, 0, 108],(4/17)),
  (.window 0 [0, 11, 144],(4/17)),
  (.window 0 [144, 151, 151, 200, 200],(1/17)),
  (.slice 0 11 [],(4/17)),
  (.mono 95 97,(2/17)),
  (.slice 97 105 [⟨(493/168),(745/252),false,1,0,0⟩],(3/17)),
  (.mono 139 144,(1/17)),
  (.slice 144 151 [],(2/17)),
  (.slice 192 196 [⟨(299/168),(115/63),false,1,1,0⟩],(2/17)),
  (.slice 241 248 [⟨(205/168),(313/252),false,1,0,1⟩],(5/17)),
  (.slice 248 249 [],(7/17)),
  (.early 196 200,(2/17))]

theorem cover_84_97_98_144_145 : Covered ⟨84,97,98,144,145⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_144_145)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_145_146 : List (Row×ℚ) := [
  (.window 1 [104, 104, 104, 141],(1/8)),
  (.window 1 [0, 0, 107],(5/24)),
  (.window 0 [0, 10, 145],(7/24)),
  (.slice 0 10 [],(7/24)),
  (.slice 97 104 [⟨(493/168),(745/252),false,1,0,0⟩],(7/24)),
  (.slice 242 249 [⟨(29/24),(155/126),false,1,0,1⟩],(7/24)),
  (.mono 104 107,(1/12)),
  (.mono 141 145,(1/8))]

theorem cover_84_97_98_145_146 : Covered ⟨84,97,98,145,146⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_145_146)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_140_141 : List (Row×ℚ) := [
  (.window 1 [0, 0, 112],(5/24)),
  (.window 0 [0, 6, 148],(1/12)),
  (.window 0 [0, 14, 140],(5/24)),
  (.window 1 [104, 107, 107, 140],(1/8)),
  (.slice 0 6 [],(7/24)),
  (.slice 98 104 [⟨(35/12),(53/18),false,1,0,0⟩],(7/24)),
  (.slice 6 14 [],(5/24)),
  (.slice 238 244 [⟨(5/4),(23/18),false,1,0,1⟩],(5/24)),
  (.slice 104 107 [],(1/4)),
  (.slice 140 148 [],(1/12)),
  (.slice 244 246 [],(1/3)),
  (.slice 246 247 [],(5/12)),
  (.slice 247 248 [],(2/3))]

theorem cover_84_98_99_140_141 : Covered ⟨84,98,99,140,141⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_141_142 : List (Row×ℚ) := [
  (.window 1 [0, 0, 111],(5/24)),
  (.window 0 [0, 7, 148],(1/12)),
  (.window 0 [0, 13, 141],(5/24)),
  (.window 1 [103, 106, 107, 141],(1/8)),
  (.slice 0 7 [],(7/24)),
  (.slice 98 103 [⟨(35/12),(53/18),false,1,0,0⟩],(7/24)),
  (.slice 7 13 [],(5/24)),
  (.slice 239 244 [⟨(26/21),(319/252),false,1,0,1⟩],(5/24)),
  (.slice 103 105 [],(1/6)),
  (.slice 105 106 [],(1/4)),
  (.slice 106 107 [],(1/8)),
  (.slice 141 148 [],(1/12)),
  (.slice 244 246 [],(1/3)),
  (.slice 246 247 [],(5/12)),
  (.slice 247 248 [],(13/24))]

theorem cover_84_98_99_141_142 : Covered ⟨84,98,99,141,142⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_142_143 : List (Row×ℚ) := [
  (.window 1 [106, 106, 106, 138],(1/8)),
  (.window 1 [0, 0, 110],(5/24)),
  (.window 0 [8, 8, 142],(7/24)),
  (.slice 0 8 [],(7/12)),
  (.slice 106 110 [],(5/24)),
  (.mono 138 142,(1/8)),
  (.slice 240 248 [⟨(103/84),(79/63),false,1,0,1⟩],(7/24))]

theorem cover_84_98_99_142_143 : Covered ⟨84,98,99,142,143⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_140_141 : List (Row×ℚ) := [
  (.window 1 [107, 107, 107, 137],(1/8)),
  (.window 1 [0, 0, 112],(5/24)),
  (.window 0 [0, 7, 147],(7/24)),
  (.slice 0 7 [],(7/24)),
  (.slice 99 106 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 140 147 [],(7/24)),
  (.slice 246 247 [],(7/24)),
  (.slice 106 107 [],(7/12)),
  (.slice 107 112 [],(5/24)),
  (.mono 137 140,(1/8))]

theorem cover_84_99_100_140_141 : Covered ⟨84,99,100,140,141⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
