import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_168_196_197_274_275 : List (Row×ℚ) := [
  (.window 0 [0, 0, 308],(1/8)),
  (.window 0 [0, 10, 298],(1/8)),
  (.window 1 [0, 24, 206],(1/8)),
  (.window 0 [0, 187, 397, 415],(1/8)),
  (.window 0 [0, 201, 383, 415],(1/8)),
  (.window 0 [188, 196, 200, 415],(1/8)),
  (.slice 0 10 [],(1/4)),
  (.slice 196 200 [⟨(184/63),(53/18),false,1,0,0⟩],(1/4)),
  (.slice 392 396 [⟨(221/126),(16/9),false,1,1,0⟩],(1/4)),
  (.slice 494 495 [],(1/4)),
  (.slice 10 24 [],(1/8)),
  (.slice 200 201 [⟨(35/12),(184/63),false,1,0,0⟩],(1/8)),
  (.slice 274 308 [],(1/8)),
  (.slice 384 392 [⟨(16/9),(115/63),false,1,1,0⟩],(1/8)),
  (.slice 480 494 [],(1/8)),
  (.mono 187 188,(1/8)),
  (.mono 188 196,(1/4)),
  (.early 396 415,(3/8))]

theorem cover_168_196_197_274_275 : Covered ⟨168,196,197,274,275⟩ :=
  covers_of_list (D:=495) (target:=true) (xs:=data_cover_168_196_197_274_275)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_196_197_275_276 : List (Row×ℚ) := [
  (.window 0 [0, 23, 286],(21/80)),
  (.window 0 [185, 200, 200, 414],(7/80)),
  (.window 1 [219, 219, 219, 263],(3/80)),
  (.window 0 [0, 188, 397, 414],(7/40)),
  (.window 1 [0, 10, 219],(3/20)),
  (.slice 0 10 [],(33/80)),
  (.slice 10 23 [],(21/80)),
  (.slice 285 286 [],(21/80)),
  (.slice 384 396 [⟨(221/126),(115/63),false,1,1,0⟩],(21/80)),
  (.slice 482 494 [],(21/80)),
  (.mono 185 188,(7/80)),
  (.mono 188 196,(21/80)),
  (.slice 196 200 [⟨(184/63),(53/18),false,1,0,0⟩],(7/40)),
  (.mono 263 275,(3/80)),
  (.slice 275 285 [],(9/80)),
  (.slice 381 384 [⟨(115/63),(307/168),false,1,1,0⟩],(7/80)),
  (.slice 494 495 [],(21/40)),
  (.early 396 397,(7/16)),
  (.early 397 414,(21/80))]

theorem cover_168_196_197_275_276 : Covered ⟨168,196,197,275,276⟩ :=
  covers_of_list (D:=495) (target:=true) (xs:=data_cover_168_196_197_275_276)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_197_198_274_275 : List (Row×ℚ) := [
  (.window 0 [202, 202, 297, 297],(2/15)),
  (.window 1 [11, 11, 219],(11/45)),
  (.window 0 [0, 11, 296],(2/9)),
  (.window 0 [0, 413, 415, 415, 446],(1/15)),
  (.slice 0 11 [],(32/45)),
  (.slice 197 202 [⟨(733/252),(1481/504),false,1,0,0⟩],(13/45)),
  (.slice 202 208 [⟨(977/336),(733/252),false,1,0,0⟩],(1/45)),
  (.slice 208 219 [],(11/45)),
  (.slice 285 296 [],(22/45)),
  (.slice 296 297 [],(4/15)),
  (.slice 415 446 [⟨(367/252),(3/2),false,2,0,0⟩,⟨(3/2),(8/5),true,1,0,0⟩],(1/15)),
  (.slice 493 494 [],(7/15)),
  (.early 399 413,(4/15)),
  (.early 413 415,(1/5))]

theorem cover_168_197_198_274_275 : Covered ⟨168,197,198,274,275⟩ :=
  covers_of_list (D:=494) (target:=true) (xs:=data_cover_168_197_198_274_275)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_197_198_275_276 : List (Row×ℚ) := [
  (.window 1 [219, 219, 219, 263],(1/8)),
  (.window 1 [1, 10, 218],(5/24)),
  (.window 0 [0, 21, 287],(7/24)),
  (.slice 0 1 [],(17/24)),
  (.slice 1 10 [],(1/2)),
  (.slice 493 494 [],(1/2)),
  (.slice 10 21 [],(7/24)),
  (.slice 197 218 [⟨(977/336),(1481/504),false,1,0,0⟩],(7/24)),
  (.slice 285 287 [],(7/24)),
  (.slice 484 493 [],(7/24)),
  (.slice 218 219 [],(3/8)),
  (.mono 263 276,(1/8)),
  (.slice 276 285 [],(1/12))]

theorem cover_168_197_198_275_276 : Covered ⟨168,197,198,275,276⟩ :=
  covers_of_list (D:=494) (target:=true) (xs:=data_cover_168_197_198_275_276)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_138_139 : List (Row×ℚ) := [
  (.window 1 [104, 109, 109, 138],(3/80)),
  (.window 1 [7, 11, 109],(9/80)),
  (.window 0 [0, 95, 199, 206],(7/40)),
  (.window 0 [0, 5, 149],(21/80)),
  (.window 0 [95, 99, 100, 206],(7/80)),
  (.window 1 [0, 7, 109],(3/80)),
  (.slice 0 5 [],(21/40)),
  (.slice 247 248 [],(21/40)),
  (.slice 5 7 [],(21/80)),
  (.slice 103 104 [],(21/80)),
  (.slice 193 197 [⟨(445/252),(457/252),false,1,1,0⟩],(21/80)),
  (.slice 7 11 [],(9/80)),
  (.mono 95 98,(21/80)),
  (.slice 98 99 [⟨(739/252),(53/18),false,1,0,0⟩],(7/40)),
  (.slice 99 100 [⟨(184/63),(739/252),false,1,0,0⟩],(7/80)),
  (.slice 104 109 [],(9/40)),
  (.slice 145 149 [],(3/20)),
  (.slice 197 198 [⟨(221/126),(445/252),false,1,1,0⟩],(7/20)),
  (.slice 242 247 [],(3/80)),
  (.early 198 199,(7/16)),
  (.early 199 206,(21/80))]

theorem cover_84_98_99_138_139 : Covered ⟨84,98,99,138,139⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_138_139)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_98_99_139_140 : List (Row×ℚ) := [
  (.window 0 [0, 6, 148],(42/139)),
  (.window 0 [95, 100, 100, 205],(14/139)),
  (.window 1 [106, 106, 108, 139],(6/139)),
  (.window 0 [181, 189, 205, 205, 205, 205],(7/278)),
  (.window 0 [0, 92, 203, 205],(7/139)),
  (.window 1 [1, 9, 108],(24/139)),
  (.slice 0 1 [],(90/139)),
  (.slice 1 6 [],(66/139)),
  (.slice 6 9 [],(24/139)),
  (.mono 92 95,(7/139)),
  (.mono 189 190,(7/139)),
  (.mono 95 98,(21/139)),
  (.slice 98 100 [⟨(184/63),(53/18),false,1,0,0⟩],(28/139)),
  (.slice 104 106 [],(42/139)),
  (.slice 106 108 [],(30/139)),
  (.mono 139 140,(6/139)),
  (.slice 140 148 [],(18/139)),
  (.mono 181 189,(7/278)),
  (.slice 193 198 [⟨(221/126),(457/252),false,1,1,0⟩],(14/139)),
  (.slice 245 246 [],(12/139)),
  (.slice 246 247 [],(54/139)),
  (.slice 247 248 [],(84/139)),
  (.early 198 203,(42/139)),
  (.early 203 205,(35/139))]

theorem cover_84_98_99_139_140 : Covered ⟨84,98,99,139,140⟩ :=
  covers_of_list (D:=248) (target:=true) (xs:=data_cover_84_98_99_139_140)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_99_100_137_138 : List (Row×ℚ) := [
  (.window 1 [0, 0, 115],(5/24)),
  (.window 1 [106, 109, 109, 137],(1/8)),
  (.window 0 [0, 8, 147],(1/12)),
  (.window 0 [0, 16, 137],(5/24)),
  (.slice 0 8 [],(7/24)),
  (.slice 99 106 [⟨(487/168),(739/252),false,1,0,0⟩],(7/24)),
  (.slice 8 16 [],(5/24)),
  (.slice 236 243 [⟨(71/56),(82/63),false,1,0,1⟩],(5/24)),
  (.slice 106 107 [],(1/6)),
  (.slice 107 109 [],(1/4)),
  (.slice 137 147 [],(1/12)),
  (.slice 243 246 [],(1/3)),
  (.slice 246 247 [],(2/3))]

theorem cover_84_99_100_137_138 : Covered ⟨84,99,100,137,138⟩ :=
  covers_of_list (D:=247) (target:=true) (xs:=data_cover_84_99_100_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_100_101_137_138 : List (Row×ℚ) := [
  (.window 1 [109, 109, 109, 134],(1/8)),
  (.window 1 [0, 0, 115],(5/24)),
  (.window 0 [0, 5, 147],(7/24)),
  (.slice 0 5 [],(7/24)),
  (.slice 100 105 [⟨(121/42),(184/63),false,1,0,0⟩],(7/24)),
  (.slice 137 147 [],(7/24)),
  (.slice 105 109 [],(7/12)),
  (.slice 109 115 [],(5/24)),
  (.mono 134 137,(1/8))]

theorem cover_84_100_101_137_138 : Covered ⟨84,100,101,137,138⟩ :=
  covers_of_list (D:=246) (target:=true) (xs:=data_cover_84_100_101_137_138)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
