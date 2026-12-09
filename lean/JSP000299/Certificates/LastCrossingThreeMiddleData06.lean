import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_100_101_134_135 : List (Row×ℚ) := [
  (.window 1 [112, 112, 112, 128],(1/32)),
  (.window 1 [0, 0, 118],(13/32)),
  (.window 0 [0, 11, 145],(3/32)),
  (.window 0 [96, 134, 134, 134],(3/32)),
  (.slice 0 11 [],(3/32)),
  (.slice 111 112 [],(3/32)),
  (.slice 134 145 [],(3/32)),
  (.slice 196 203 [⟨(61/36),(16/9),false,1,1,0⟩],(3/32)),
  (.slice 210 234 [⟨(167/126),(39/28),false,1,0,1⟩,⟨(121/84),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(3/32)),
  (.mono 96 100,(3/32)),
  (.mono 118 128,(13/32)),
  (.mono 128 134,(7/16)),
  (.slice 234 245 [⟨(9/7),(167/126),false,1,0,1⟩],(3/8)),
  (.slice 245 246 [],(15/32)),
  (.early 203 210,(3/32))]

theorem cover_84_100_101_134_135 : Covered ⟨84,100,101,134,135⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_134_135)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_198_199_270_271 : List (Row×ℚ) := [
  (.window 0 [0, 12, 294],(1/4)),
  (.window 0 [200, 203, 419, 419, 447],(1/12)),
  (.window 1 [0, 12, 222],(1/4)),
  (.window 0 [188, 269, 270, 270],(1/12)),
  (.slice 0 12 [],(1/2)),
  (.mono 188 198,(1/12)),
  (.mono 269 270,(1/12)),
  (.slice 198 200 [⟨(184/63),(739/252),false,1,0,0⟩],(1/6)),
  (.slice 398 401 [⟨(869/504),(439/252),false,1,1,0⟩],(1/6)),
  (.slice 200 203 [⟨(209/72),(184/63),false,1,0,0⟩],(1/12)),
  (.slice 386 398 [⟨(439/252),(457/252),false,1,1,0⟩],(1/12)),
  (.slice 419 447 [⟨(731/504),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/12)),
  (.slice 467 468 [⟨(167/126),(671/504),false,1,0,1⟩],(1/12)),
  (.slice 210 222 [],(1/4)),
  (.slice 282 294 [],(1/4)),
  (.slice 468 492 [⟨(31/24),(167/126),false,1,0,1⟩],(1/4)),
  (.slice 492 493 [],(3/4)),
  (.early 401 419,(1/4))]

theorem cover_168_198_199_270_271 : Covered ⟨168,198,199,270,271⟩ :=
  covers_of_list (D:=493) (target:=true) (xs:=data_cover_168_198_199_270_271)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_198_199_271_272 : List (Row×ℚ) := [
  (.window 0 [0, 19, 287],(7/22)),
  (.window 0 [202, 203, 418, 418, 447],(1/11)),
  (.window 0 [188, 188, 203, 418],(1/22)),
  (.window 1 [217, 217, 219, 271],(1/22)),
  (.window 1 [0, 12, 221],(2/11)),
  (.slice 0 12 [],(1/2)),
  (.slice 12 19 [],(7/22)),
  (.slice 283 287 [],(7/22)),
  (.slice 485 488 [],(7/22)),
  (.mono 188 198,(1/11)),
  (.slice 198 202 [⟨(733/252),(739/252),false,1,0,0⟩],(5/22)),
  (.slice 217 219 [],(5/22)),
  (.slice 202 203 [⟨(209/72),(733/252),false,1,0,0⟩],(3/22)),
  (.slice 271 283 [],(3/22)),
  (.slice 219 221 [],(2/11)),
  (.slice 400 401 [⟨(869/504),(109/63),false,1,1,0⟩],(2/11)),
  (.slice 386 400 [⟨(109/63),(457/252),false,1,1,0⟩],(1/11)),
  (.slice 418 447 [⟨(731/504),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/11)),
  (.slice 488 490 [],(9/22)),
  (.slice 490 492 [],(5/11)),
  (.slice 492 493 [],(7/11)),
  (.early 401 418,(7/22))]

theorem cover_168_198_199_271_272 : Covered ⟨168,198,199,271,272⟩ :=
  covers_of_list (D:=493) (target:=true) (xs:=data_cover_168_198_199_271_272)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_199_200_270_271 : List (Row×ℚ) := [
  (.window 1 [222, 222, 222, 259],(1/8)),
  (.window 1 [0, 0, 234],(5/16)),
  (.window 0 [0, 13, 292],(3/16)),
  (.slice 0 13 [],(3/16)),
  (.slice 199 212 [⟨(971/336),(1475/504),false,1,0,0⟩],(3/16)),
  (.slice 270 292 [],(3/16)),
  (.slice 491 492 [],(3/16)),
  (.slice 212 222 [],(3/8)),
  (.mono 234 259,(5/16)),
  (.mono 259 270,(7/16))]

theorem cover_168_199_200_270_271 : Covered ⟨168,199,200,270,271⟩ :=
  covers_of_list (D:=492) (target:=true) (xs:=data_cover_168_199_200_270_271)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_199_200_271_272 : List (Row×ℚ) := [
  (.window 1 [0, 0, 233],(5/16)),
  (.window 0 [0, 13, 292],(3/16)),
  (.window 1 [213, 220, 220, 271],(1/8)),
  (.slice 0 13 [],(3/16)),
  (.slice 199 212 [⟨(971/336),(1475/504),false,1,0,0⟩],(3/16)),
  (.slice 271 292 [],(3/16)),
  (.slice 212 213 [],(3/8)),
  (.slice 213 220 [],(1/4)),
  (.mono 233 271,(5/16)),
  (.slice 484 491 [],(1/8)),
  (.slice 491 492 [],(9/16))]

theorem cover_168_199_200_271_272 : Covered ⟨168,199,200,271,272⟩ :=
  covers_of_list (D:=492) (target:=true) (xs:=data_cover_168_199_200_271_272)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_136_137 : List (Row×ℚ) := [
  (.window 0 [0, 7, 147],(7/24)),
  (.window 1 [106, 110, 110, 136],(1/8)),
  (.window 1 [6, 9, 104],(1/12)),
  (.window 1 [0, 7, 110],(1/8)),
  (.slice 0 6 [],(7/12)),
  (.slice 6 7 [],(1/2)),
  (.slice 7 9 [],(1/12)),
  (.slice 142 143 [],(1/12)),
  (.slice 240 242 [],(1/12)),
  (.slice 99 104 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 145 147 [],(7/24)),
  (.slice 104 106 [],(5/24)),
  (.slice 143 145 [],(5/24)),
  (.slice 242 246 [],(5/24)),
  (.slice 106 110 [],(3/8)),
  (.slice 246 247 [],(7/8))]

theorem cover_84_99_100_136_137 : Covered ⟨84,99,100,136,137⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_135_136 : List (Row×ℚ) := [
  (.window 1 [111, 111, 111, 130],(1/32)),
  (.window 1 [0, 0, 117],(13/32)),
  (.window 0 [0, 8, 145],(3/32)),
  (.window 0 [93, 135, 135, 135],(3/32)),
  (.slice 0 8 [],(3/32)),
  (.slice 108 111 [],(3/32)),
  (.slice 135 145 [],(3/32)),
  (.slice 193 203 [⟨(61/36),(151/84),false,1,1,0⟩],(3/32)),
  (.slice 209 235 [⟨(331/252),(29/21),false,1,0,1⟩,⟨(121/84),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(3/32)),
  (.mono 93 100,(3/32)),
  (.mono 117 130,(13/32)),
  (.mono 130 135,(7/16)),
  (.slice 235 245 [⟨(107/84),(331/252),false,1,0,1⟩],(3/8)),
  (.slice 245 246 [],(15/32)),
  (.early 203 209,(3/32))]

theorem cover_84_100_101_135_136 : Covered ⟨84,100,101,135,136⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_135_136)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_136_137 : List (Row×ℚ) := [
  (.window 1 [110, 110, 110, 132],(1/12)),
  (.window 1 [0, 0, 116],(1/4)),
  (.window 0 [131, 131, 131, 131],(1/24)),
  (.window 0 [0, 14, 138],(1/4)),
  (.slice 0 14 [],(1/4)),
  (.slice 100 110 [⟨(121/42),(184/63),false,1,0,0⟩],(1/4)),
  (.slice 114 116 [],(1/4)),
  (.slice 136 138 [],(1/4)),
  (.mono 131 132,(1/6)),
  (.mono 132 136,(1/4)),
  (.slice 231 238 [⟨(23/18),(49/36),false,1,0,1⟩],(1/6)),
  (.slice 238 246 [⟨(53/42),(23/18),false,1,0,1⟩],(5/12))]

theorem cover_84_100_101_136_137 : Covered ⟨84,100,101,136,137⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_136_137)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
