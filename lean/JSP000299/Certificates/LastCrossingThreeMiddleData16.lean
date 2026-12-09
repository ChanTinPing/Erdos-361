import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_100_101_140_141 : List (Row×ℚ) := [
  (.window 0 [111, 111, 135, 141],(3/58)),
  (.window 1 [106, 106, 106, 140],(1/29)),
  (.window 1 [0, 0, 112],(23/87)),
  (.window 0 [8, 8, 140],(16/87)),
  (.window 0 [0, 134, 140, 224],(3/29)),
  (.slice 0 8 [],(32/87)),
  (.slice 108 111 [],(32/87)),
  (.slice 100 106 [⟨(121/42),(184/63),false,1,0,0⟩],(3/29)),
  (.slice 211 224 [⟨(13/9),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(3/29)),
  (.slice 234 235 [⟨(331/252),(37/28),false,1,0,1⟩],(3/29)),
  (.slice 111 112 [],(23/87)),
  (.mono 134 135,(3/29)),
  (.mono 135 140,(9/58)),
  (.slice 140 141 [],(3/58)),
  (.slice 235 240 [⟨(79/63),(331/252),false,1,0,1⟩],(9/58)),
  (.slice 240 241 [⟨(313/252),(79/63),false,1,0,1⟩],(77/174)),
  (.slice 241 246 [⟨(17/14),(313/252),false,1,0,1⟩],(43/87))]

theorem cover_84_100_101_140_141 : Covered ⟨84,100,101,140,141⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_141_142 : List (Row×ℚ) := [
  (.window 1 [106, 106, 106, 139],(1/8)),
  (.window 1 [0, 0, 111],(5/24)),
  (.window 0 [7, 8, 141],(7/24)),
  (.slice 0 7 [],(7/12)),
  (.slice 7 8 [],(7/24)),
  (.slice 240 247 [⟨(205/168),(79/63),false,1,0,1⟩],(7/24)),
  (.mono 106 107,(1/12)),
  (.slice 107 111 [],(5/24)),
  (.mono 139 141,(1/8))]

theorem cover_84_99_100_141_142 : Covered ⟨84,99,100,141,142⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_142_143 : List (Row×ℚ) := [
  (.window 1 [105, 105, 105, 141],(1/8)),
  (.window 1 [0, 0, 110],(5/24)),
  (.window 0 [0, 11, 142],(7/24)),
  (.slice 0 11 [],(7/24)),
  (.slice 99 105 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 241 247 [⟨(29/24),(313/252),false,1,0,1⟩],(7/24)),
  (.mono 105 110,(1/12)),
  (.mono 141 142,(1/8))]

theorem cover_84_99_100_142_143 : Covered ⟨84,99,100,142,143⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_141_142 : List (Row×ℚ) := [
  (.window 0 [111, 111, 136, 140],(1/32)),
  (.window 1 [105, 105, 105, 142],(3/32)),
  (.window 1 [0, 0, 111],(7/32)),
  (.window 0 [0, 10, 142],(9/32)),
  (.slice 0 10 [],(9/32)),
  (.slice 100 105 [⟨(121/42),(184/63),false,1,0,0⟩],(9/32)),
  (.slice 110 111 [],(9/32)),
  (.mono 136 140,(1/32)),
  (.mono 140 141,(1/16)),
  (.slice 141 142 [],(3/8)),
  (.slice 211 236 [⟨(82/63),(55/42),false,1,0,1⟩,⟨(121/84),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/16)),
  (.slice 236 240 [⟨(79/63),(82/63),false,1,0,1⟩],(3/32)),
  (.slice 240 242 [⟨(155/126),(79/63),false,1,0,1⟩],(1/8)),
  (.slice 242 246 [⟨(101/84),(155/126),false,1,0,1⟩],(13/32))]

theorem cover_84_100_101_141_142 : Covered ⟨84,100,101,141,142⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_141_142)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_142_143 : List (Row×ℚ) := [
  (.window 0 [111, 111, 137, 139],(1/32)),
  (.window 1 [104, 104, 104, 144],(3/32)),
  (.window 1 [0, 0, 110],(7/32)),
  (.window 0 [0, 10, 142],(9/32)),
  (.slice 0 10 [],(9/32)),
  (.slice 100 104 [⟨(121/42),(184/63),false,1,0,0⟩],(9/32)),
  (.slice 110 111 [],(1/16)),
  (.slice 211 237 [⟨(325/252),(109/84),false,1,0,1⟩,⟨(121/84),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/16)),
  (.mono 137 139,(1/32)),
  (.mono 139 142,(1/16)),
  (.slice 142 144 [],(3/32)),
  (.slice 237 239 [⟨(319/252),(325/252),false,1,0,1⟩],(3/32)),
  (.slice 239 242 [⟨(155/126),(319/252),false,1,0,1⟩],(1/8)),
  (.slice 242 246 [⟨(25/21),(155/126),false,1,0,1⟩],(13/32))]

theorem cover_84_100_101_142_143 : Covered ⟨84,100,101,142,143⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_142_143)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_143_144 : List (Row×ℚ) := [
  (.window 1 [105, 105, 105, 140],(1/8)),
  (.window 1 [0, 0, 109],(5/24)),
  (.window 0 [0, 11, 143],(7/24)),
  (.slice 0 11 [],(7/24)),
  (.slice 98 105 [⟨(35/12),(53/18),false,1,0,0⟩],(7/24)),
  (.slice 241 248 [⟨(17/14),(313/252),false,1,0,1⟩],(7/24)),
  (.mono 105 109,(1/12)),
  (.mono 140 143,(1/8))]

theorem cover_84_98_99_143_144 : Covered ⟨84,98,99,143,144⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_144_145 : List (Row×ℚ) := [
  (.window 1 [104, 104, 104, 142],(1/8)),
  (.window 1 [0, 0, 108],(5/24)),
  (.window 0 [0, 10, 144],(7/24)),
  (.slice 0 10 [],(7/24)),
  (.slice 98 104 [⟨(35/12),(53/18),false,1,0,0⟩],(7/24)),
  (.slice 242 248 [⟨(101/84),(155/126),false,1,0,1⟩],(7/24)),
  (.mono 104 108,(1/12)),
  (.mono 142 144,(1/8))]

theorem cover_84_98_99_144_145 : Covered ⟨84,98,99,144,145⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_144_145)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_145_146 : List (Row×ℚ) := [
  (.window 0 [106, 112, 141, 141],(1/38)),
  (.window 1 [103, 103, 103, 144],(3/38)),
  (.window 1 [0, 0, 107],(9/38)),
  (.window 0 [0, 11, 145],(9/38)),
  (.window 0 [11, 145, 145, 199],(1/19)),
  (.slice 0 11 [],(11/38)),
  (.slice 98 103 [⟨(35/12),(53/18),false,1,0,0⟩],(9/38)),
  (.mono 106 107,(1/38)),
  (.mono 204 210,(1/38)),
  (.mono 107 109,(5/19)),
  (.slice 109 112 [],(1/38)),
  (.mono 141 144,(1/19)),
  (.mono 199 204,(1/19)),
  (.mono 144 145,(5/38)),
  (.slice 239 243 [⟨(307/252),(53/42),false,1,0,1⟩],(1/19)),
  (.slice 243 248 [⟨(25/21),(307/252),false,1,0,1⟩],(15/38))]

theorem cover_84_98_99_145_146 : Covered ⟨84,98,99,145,146⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_145_146)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
