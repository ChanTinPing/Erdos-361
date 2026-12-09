import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_103_104_134_135 : List (Row×ℚ) := [
  (.mass 206,(1/38)),
  (.slice 206 243 [⟨(69/56),(39/28),false,1,0,1⟩,⟨(475/336),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩,⟨(269/168),(209/126),false,1,1,0⟩],(1/38))]

theorem cover_84_103_104_134_135 : Covered ⟨84,103,104,134,135⟩ :=
  covers_of_list (D:=243) (target:=false) (xs:=data_cover_84_103_104_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_102_103_135_136 : List (Row×ℚ) := [
  (.mass 204,(1/41)),
  (.slice 204 208 [⟨(103/63),(106/63),false,1,1,0⟩],(1/41)),
  (.slice 209 244 [⟨(26/21),(29/21),false,1,0,1⟩,⟨(239/168),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/41)),
  (.early 208 209,(1/41))]

theorem cover_84_102_103_135_136 : Covered ⟨84,102,103,135,136⟩ :=
  covers_of_list (D:=244) (target:=false) (xs:=data_cover_84_102_103_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_102_103_136_137 : List (Row×ℚ) := [
  (.mass 204,(1/41)),
  (.slice 204 244 [⟨(103/84),(115/84),false,1,0,1⟩,⟨(239/168),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩,⟨(137/84),(106/63),false,1,1,0⟩],(1/41))]

theorem cover_84_102_103_136_137 : Covered ⟨84,102,103,136,137⟩ :=
  covers_of_list (D:=244) (target:=false) (xs:=data_cover_84_102_103_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_137_138 : List (Row×ℚ) := [
  (.window 1 [0, 0, 115],(1/3)),
  (.window 0 [0, 6, 145],(1/6)),
  (.window 0 [131, 131, 131, 131],(1/8)),
  (.slice 0 6 [],(1/6)),
  (.slice 101 107 [⟨(481/168),(733/252),false,1,0,0⟩],(1/6)),
  (.slice 137 145 [],(1/6)),
  (.slice 107 115 [],(1/3)),
  (.mono 131 137,(1/2)),
  (.slice 232 245 [⟨(69/56),(85/63),false,1,0,1⟩],(1/2))]

theorem cover_84_101_102_137_138 : Covered ⟨84,101,102,137,138⟩ :=
  covers_of_list (D:=245) (target:=true) (xs:=data_cover_84_101_102_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_138_139 : List (Row×ℚ) := [
  (.window 1 [107, 107, 107, 139],(1/8)),
  (.window 1 [0, 0, 114],(5/24)),
  (.window 0 [6, 7, 138],(7/24)),
  (.slice 0 6 [],(7/12)),
  (.slice 6 7 [],(7/24)),
  (.slice 239 245 [⟨(205/168),(319/252),false,1,0,1⟩],(7/24)),
  (.mono 107 108,(1/12)),
  (.slice 108 114 [],(5/24)),
  (.slice 138 139 [],(1/8))]

theorem cover_84_101_102_138_139 : Covered ⟨84,101,102,138,139⟩ :=
  covers_of_list (D:=245) (target:=true) (xs:=data_cover_84_101_102_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_139_140 : List (Row×ℚ) := [
  (.window 0 [110, 110, 133, 144],(1/8)),
  (.window 1 [0, 0, 113],(1/4)),
  (.window 0 [7, 8, 139],(1/4)),
  (.slice 0 7 [],(1/2)),
  (.slice 109 110 [],(1/2)),
  (.slice 7 8 [],(1/4)),
  (.slice 108 109 [],(1/4)),
  (.slice 110 113 [],(1/4)),
  (.slice 211 234 [⟨(167/126),(4/3),false,1,0,1⟩,⟨(481/336),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/4)),
  (.mono 133 139,(1/8)),
  (.slice 139 144 [],(1/8)),
  (.slice 234 240 [⟨(79/63),(167/126),false,1,0,1⟩],(3/8)),
  (.slice 240 245 [⟨(29/24),(79/63),false,1,0,1⟩],(5/8))]

theorem cover_84_101_102_139_140 : Covered ⟨84,101,102,139,140⟩ :=
  covers_of_list (D:=245) (target:=true) (xs:=data_cover_84_101_102_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_102_103_137_138 : List (Row×ℚ) := [
  (.mass 204,(1/41)),
  (.slice 204 244 [⟨(17/14),(19/14),false,1,0,1⟩,⟨(239/168),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩,⟨(137/84),(106/63),false,1,1,0⟩],(1/41))]

theorem cover_84_102_103_137_138 : Covered ⟨84,102,103,137,138⟩ :=
  covers_of_list (D:=244) (target:=false) (xs:=data_cover_84_102_103_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_140_141 : List (Row×ℚ) := [
  (.mass 186,(1/18)),
  (.window 0 [175, 204, 204, 204, 204, 204],(1/108)),
  (.mono 175 186,(1/108)),
  (.slice 186 188 [],(5/108)),
  (.early 188 204,(5/108))]

theorem cover_84_93_94_140_141 : Covered ⟨84,93,94,140,141⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_140_141)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
