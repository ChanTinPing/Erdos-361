import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_168_189_190_290_291 : List (Row×ℚ) := [
  (.mass 378,(1/21)),
  (.window 0 [392, 399, 399, 399, 399, 399],(1/126)),
  (.slice 378 380 [⟨(89/48),(67/36),false,1,1,0⟩],(1/21)),
  (.early 380 392,(1/21)),
  (.early 392 399,(5/126))]

theorem cover_168_189_190_290_291 : Covered ⟨168,189,190,290,291⟩ :=
  covers_of_list (D:=502) (target:=false) (xs:=data_cover_168_189_190_290_291)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_291_292 : List (Row×ℚ) := [
  (.mass 378,(1/21)),
  (.window 0 [397, 398, 398, 398, 398, 398],(1/126)),
  (.slice 378 380 [⟨(89/48),(67/36),false,1,1,0⟩],(1/21)),
  (.early 380 397,(1/21)),
  (.early 397 398,(5/126))]

theorem cover_168_189_190_291_292 : Covered ⟨168,189,190,291,292⟩ :=
  covers_of_list (D:=502) (target:=false) (xs:=data_cover_168_189_190_291_292)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_286_287 : List (Row×ℚ) := [
  (.mass 380,(6/131)),
  (.window 0 [371, 403, 403, 403, 403, 403],(1/131)),
  (.mono 371 380,(1/131)),
  (.slice 380 382 [⟨(103/56),(233/126),false,1,1,0⟩],(5/131)),
  (.early 382 403,(5/131))]

theorem cover_168_190_191_286_287 : Covered ⟨168,190,191,286,287⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_286_287)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_287_288 : List (Row×ℚ) := [
  (.mass 380,(6/121)),
  (.window 0 [376, 402, 402, 402, 402, 402],(1/121)),
  (.mono 376 380,(1/121)),
  (.slice 380 382 [⟨(103/56),(233/126),false,1,1,0⟩],(5/121)),
  (.early 382 402,(5/121))]

theorem cover_168_190_191_287_288 : Covered ⟨168,190,191,287,288⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_287_288)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_191_192_286_287 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/2)),
  (.window 0 [0, 0, 313],(1/4)),
  (.window 0 [370, 403, 403, 403, 403, 403],(1/8)),
  (.mono 188 191,(1)),
  (.mono 313 370,(1/4)),
  (.mono 370 379,(3/8)),
  (.slice 379 384 [⟨(115/63),(935/504),false,1,1,0⟩],(5/8)),
  (.early 384 403,(5/8))]

theorem cover_168_191_192_286_287 : Covered ⟨168,191,192,286,287⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_286_287)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_191_192_287_288 : List (Row×ℚ) := [
  (.window 0 [0, 188, 188],(1/2)),
  (.window 0 [0, 0, 313],(1/4)),
  (.window 0 [375, 402, 402, 402, 402, 402],(1/8)),
  (.mono 188 191,(1)),
  (.mono 313 375,(1/4)),
  (.mono 375 379,(3/8)),
  (.slice 379 384 [⟨(115/63),(935/504),false,1,1,0⟩],(5/8)),
  (.early 384 402,(5/8))]

theorem cover_168_191_192_287_288 : Covered ⟨168,191,192,287,288⟩ :=
  covers_of_list (D:=500) (target:=true) (xs:=data_cover_168_191_192_287_288)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_288_289 : List (Row×ℚ) := [
  (.mass 380,(6/113)),
  (.window 0 [381, 401, 401, 401, 401, 401],(1/113)),
  (.slice 380 381 [⟨(929/504),(233/126),false,1,1,0⟩],(6/113)),
  (.slice 381 382 [⟨(103/56),(929/504),false,1,1,0⟩],(5/113)),
  (.early 382 401,(5/113))]

theorem cover_168_190_191_288_289 : Covered ⟨168,190,191,288,289⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_288_289)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_190_191_289_290 : List (Row×ℚ) := [
  (.mass 380,(6/113)),
  (.window 0 [386, 400, 400, 400, 400, 400],(1/113)),
  (.slice 380 382 [⟨(103/56),(233/126),false,1,1,0⟩],(6/113)),
  (.early 382 386,(6/113)),
  (.early 386 400,(5/113))]

theorem cover_168_190_191_289_290 : Covered ⟨168,190,191,289,290⟩ :=
  covers_of_list (D:=501) (target:=false) (xs:=data_cover_168_190_191_289_290)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
