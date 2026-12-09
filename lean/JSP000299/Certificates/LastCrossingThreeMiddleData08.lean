import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_99_100_138_139 : List (Row×ℚ) := [
  (.window 1 [0, 0, 114],(5/24)),
  (.window 0 [0, 5, 148],(1/12)),
  (.window 0 [0, 15, 138],(5/24)),
  (.window 1 [106, 107, 109, 138],(1/8)),
  (.slice 0 5 [],(7/24)),
  (.slice 99 104 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 5 15 [],(5/24)),
  (.slice 237 244 [⟨(211/168),(325/252),false,1,0,1⟩],(5/24)),
  (.slice 104 106 [],(3/8)),
  (.slice 106 107 [],(1/4)),
  (.slice 107 109 [],(1/8)),
  (.slice 138 148 [],(1/12)),
  (.slice 244 245 [],(1/3)),
  (.slice 245 247 [],(11/24))]

theorem cover_84_99_100_138_139 : Covered ⟨84,99,100,138,139⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_139_140 : List (Row×ℚ) := [
  (.window 1 [108, 108, 108, 135],(1/8)),
  (.window 1 [0, 0, 113],(5/24)),
  (.window 0 [0, 6, 147],(7/24)),
  (.slice 0 6 [],(7/24)),
  (.slice 99 105 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 139 147 [],(7/24)),
  (.slice 246 247 [],(7/24)),
  (.slice 105 108 [],(7/12)),
  (.slice 108 113 [],(5/24)),
  (.mono 135 139,(1/8))]

theorem cover_84_99_100_139_140 : Covered ⟨84,99,100,139,140⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_138_139 : List (Row×ℚ) := [
  (.window 1 [108, 108, 108, 136],(1/8)),
  (.window 1 [0, 0, 114],(5/24)),
  (.window 0 [0, 6, 146],(7/24)),
  (.slice 0 6 [],(7/24)),
  (.slice 100 106 [⟨(121/42),(184/63),false,1,0,0⟩],(7/24)),
  (.slice 138 146 [],(7/24)),
  (.slice 106 108 [],(7/12)),
  (.slice 108 114 [],(5/24)),
  (.mono 136 138,(1/8))]

theorem cover_84_100_101_138_139 : Covered ⟨84,100,101,138,139⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_139_140 : List (Row×ℚ) := [
  (.window 1 [107, 107, 107, 138],(1/8)),
  (.window 1 [0, 0, 113],(5/24)),
  (.window 0 [7, 7, 139],(7/24)),
  (.slice 0 7 [],(7/12)),
  (.slice 107 113 [],(5/24)),
  (.mono 138 139,(1/8)),
  (.slice 239 246 [⟨(103/84),(319/252),false,1,0,1⟩],(7/24))]

theorem cover_84_100_101_139_140 : Covered ⟨84,100,101,139,140⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_134_135 : List (Row×ℚ) := [
  (.mass 202,(1/44)),
  (.slice 202 205 [⟨(421/252),(215/126),false,1,1,0⟩],(1/44)),
  (.slice 210 245 [⟨(71/56),(39/28),false,1,0,1⟩,⟨(481/336),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/44)),
  (.early 205 210,(1/44))]

theorem cover_84_101_102_134_135 : Covered ⟨84,101,102,134,135⟩ :=
  covers_of_list (D:=245) (target:=false) (xs:=data_cover_84_101_102_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_135_136 : List (Row×ℚ) := [
  (.window 1 [0, 0, 117],(1/2)),
  (.window 0 [129, 129, 129, 129],(1/8)),
  (.mono 117 129,(1/2)),
  (.mono 129 135,(1)),
  (.slice 230 245 [⟨(211/168),(173/126),false,1,0,1⟩],(1/2))]

theorem cover_84_101_102_135_136 : Covered ⟨84,101,102,135,136⟩ :=
  covers_of_list (D:=245) (target:=true) (xs:=data_cover_84_101_102_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_101_102_136_137 : List (Row×ℚ) := [
  (.window 0 [110, 129, 129, 129],(1/8)),
  (.window 1 [0, 0, 116],(1/2)),
  (.mono 110 116,(1/8)),
  (.mono 116 129,(5/8)),
  (.mono 129 136,(1)),
  (.slice 211 230 [⟨(481/336),(3/2),false,2,0,0⟩,⟨(3/2),(403/252),true,1,0,0⟩],(1/8)),
  (.slice 230 245 [⟨(209/168),(115/84),false,1,0,1⟩],(1/2))]

theorem cover_84_101_102_136_137 : Covered ⟨84,101,102,136,137⟩ :=
  covers_of_list (D:=245) (target:=true) (xs:=data_cover_84_101_102_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_102_103_134_135 : List (Row×ℚ) := [
  (.mass 204,(1/41)),
  (.slice 204 208 [⟨(103/63),(106/63),false,1,1,0⟩],(1/41)),
  (.slice 210 244 [⟨(5/4),(39/28),false,1,0,1⟩,⟨(239/168),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/41)),
  (.early 208 210,(1/41))]

theorem cover_84_102_103_134_135 : Covered ⟨84,102,103,134,135⟩ :=
  covers_of_list (D:=244) (target:=false) (xs:=data_cover_84_102_103_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
