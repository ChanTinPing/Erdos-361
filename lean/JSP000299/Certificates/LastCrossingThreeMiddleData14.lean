import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_168_191_192_288_289 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/2)),
  (.window 0 [0, 0, 313],(1/4)),
  (.window 0 [380, 401, 401, 401, 401, 401],(1/8)),
  (.mono 188 191,(1)),
  (.mono 313 379,(1/4)),
  (.slice 379 380 [⟨(233/126),(935/504),false,1,1,0⟩],(3/4)),
  (.slice 380 384 [⟨(115/63),(233/126),false,1,1,0⟩],(5/8)),
  (.early 384 401,(5/8))]

theorem cover_168_191_192_288_289 : Covered ⟨168,191,192,288,289⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_288_289)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_191_192_289_290 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/3)),
  (.window 0 [0, 0, 313],(2/9)),
  (.window 0 [385, 400, 400, 400, 400, 400],(1/9)),
  (.window 1 [0, 0, 215],(1/9)),
  (.mono 188 191,(2/3)),
  (.slice 191 215 [⟨(995/336),(1499/504),false,1,0,0⟩],(1/9)),
  (.slice 289 313 [],(2/9)),
  (.slice 379 384 [⟨(115/63),(935/504),false,1,1,0⟩],(2/3)),
  (.early 384 385,(2/3)),
  (.early 385 400,(5/9))]

theorem cover_168_191_192_289_290 : Covered ⟨168,191,192,289,290⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_289_290)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_290_291 : List (Row×ℚ) := [
  (.mass 380,(6/113)),
  (.window 0 [391, 399, 399, 399, 399, 399],(1/113)),
  (.slice 380 382 [⟨(103/56),(233/126),false,1,1,0⟩],(6/113)),
  (.early 382 391,(6/113)),
  (.early 391 399,(5/113))]

theorem cover_168_190_191_290_291 : Covered ⟨168,190,191,290,291⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_290_291)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_291_292 : List (Row×ℚ) := [
  (.mass 380,(6/113)),
  (.window 0 [396, 398, 398, 398, 398, 398],(1/113)),
  (.slice 380 382 [⟨(103/56),(233/126),false,1,1,0⟩],(6/113)),
  (.early 382 396,(6/113)),
  (.early 396 398,(5/113))]

theorem cover_168_190_191_291_292 : Covered ⟨168,190,191,291,292⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_291_292)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_191_192_290_291 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/3)),
  (.window 0 [0, 0, 313],(2/9)),
  (.window 0 [390, 399, 399, 399, 399, 399],(1/9)),
  (.window 1 [0, 0, 214],(1/9)),
  (.mono 188 191,(2/3)),
  (.slice 191 214 [⟨(995/336),(1499/504),false,1,0,0⟩],(1/9)),
  (.slice 290 313 [],(2/9)),
  (.slice 379 384 [⟨(115/63),(935/504),false,1,1,0⟩],(2/3)),
  (.early 384 390,(2/3)),
  (.early 390 399,(5/9))]

theorem cover_168_191_192_290_291 : Covered ⟨168,191,192,290,291⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_290_291)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_191_192_291_292 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/3)),
  (.window 0 [0, 0, 313],(2/9)),
  (.window 0 [395, 398, 398, 398, 398, 398],(1/9)),
  (.window 1 [0, 0, 213],(1/9)),
  (.mono 188 191,(2/3)),
  (.slice 191 213 [⟨(995/336),(1499/504),false,1,0,0⟩],(1/9)),
  (.slice 291 313 [],(2/9)),
  (.slice 379 384 [⟨(115/63),(935/504),false,1,1,0⟩],(2/3)),
  (.early 384 395,(2/3)),
  (.early 395 398,(5/9))]

theorem cover_168_191_192_291_292 : Covered ⟨168,191,192,291,292⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_291_292)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_96_97_143_144 : List (Row×ℚ) := [
  (.window 0 [0, 95, 95],(1/5)),
  (.window 0 [0, 3, 153],(2/15)),
  (.window 0 [0, 99, 201, 202],(1/15)),
  (.window 0 [2, 98, 201, 201],(1/3)),
  (.window 1 [0, 9, 104],(1/15)),
  (.slice 0 2 [],(8/15)),
  (.slice 2 3 [],(1/5)),
  (.slice 249 250 [],(1/5)),
  (.slice 3 9 [],(1/15)),
  (.slice 99 104 [],(1/15)),
  (.slice 143 152 [],(1/15)),
  (.slice 201 202 [],(1/15)),
  (.slice 247 249 [],(1/15)),
  (.mono 95 96,(2/5)),
  (.slice 152 153 [],(2/15)),
  (.slice 191 194 [⟨(38/21),(463/252),false,1,1,0⟩],(2/5)),
  (.early 194 195,(11/15)),
  (.early 195 201,(4/5))]

theorem cover_84_96_97_143_144 : Covered ⟨84,96,97,143,144⟩ :=
  covers_of_list (D:=250) (target:=true) (xs:=data_cover_84_96_97_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_97_98_143_144 : List (Row×ℚ) := [
  (.window 0 [6, 143, 151, 201],(1/7)),
  (.window 0 [0, 0, 155],(1/7)),
  (.window 0 [99, 99, 151, 152],(1/14)),
  (.window 1 [0, 10, 106],(2/7)),
  (.slice 0 6 [],(3/7)),
  (.slice 6 10 [],(2/7)),
  (.slice 97 99 [⟨(493/168),(745/252),false,1,0,0⟩],(2/7)),
  (.slice 103 106 [],(2/7)),
  (.slice 99 103 [],(1/7)),
  (.slice 143 151 [],(1/7)),
  (.slice 153 155 [],(1/7)),
  (.slice 240 248 [⟨(69/56),(79/63),false,1,0,1⟩],(1/7)),
  (.mono 151 152,(1/14)),
  (.mono 152 153,(1/7)),
  (.slice 248 249 [],(5/14)),
  (.early 196 201,(1/7))]

theorem cover_84_97_98_143_144 : Covered ⟨84,97,98,143,144⟩ :=
  covers_of_list (D:=249) (target:=true) (xs:=data_cover_84_97_98_143_144)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
