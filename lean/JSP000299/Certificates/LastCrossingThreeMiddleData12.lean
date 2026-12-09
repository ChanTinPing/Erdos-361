import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_144_145 : List (Row×ℚ) := [
  (.mass 186,(3/43)),
  (.window 0 [195, 200, 200, 200, 200, 200],(1/86)),
  (.slice 186 188 [],(3/43)),
  (.early 188 195,(3/43)),
  (.early 195 200,(5/86))]

theorem cover_84_93_94_144_145 : Covered ⟨84,93,94,144,145⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_144_145)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_145_146 : List (Row×ℚ) := [
  (.mass 186,(3/43)),
  (.window 0 [199, 199, 199, 199, 199, 200],(1/86)),
  (.slice 186 188 [],(3/43)),
  (.slice 199 200 [],(1/86)),
  (.early 188 199,(3/43))]

theorem cover_84_93_94_145_146 : Covered ⟨84,93,94,145,146⟩ :=
  covers_of_list (D:=253) (target:=false) (xs:=data_cover_84_93_94_145_146)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_288_289 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [383, 401, 401, 401, 401, 401],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.early 378 383,(6/139)),
  (.early 383 401,(5/139))]

theorem cover_168_188_189_288_289 : Covered ⟨168,188,189,288,289⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_288_289)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_289_290 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [388, 400, 400, 400, 400, 400],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.early 378 388,(6/139)),
  (.early 388 400,(5/139))]

theorem cover_168_188_189_289_290 : Covered ⟨168,188,189,289,290⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_289_290)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_288_289 : List (Row×ℚ) := [
  (.mass 378,(1/21)),
  (.window 0 [382, 401, 401, 401, 401, 401],(1/126)),
  (.slice 378 380 [⟨(89/48),(67/36),false,1,1,0⟩],(1/21)),
  (.early 380 382,(1/21)),
  (.early 382 401,(5/126))]

theorem cover_168_189_190_288_289 : Covered ⟨168,189,190,288,289⟩ :=
  covers_of_list (D:=502) (target:=false) (xs:=data_cover_168_189_190_288_289)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_189_190_289_290 : List (Row×ℚ) := [
  (.mass 378,(1/21)),
  (.window 0 [387, 400, 400, 400, 400, 400],(1/126)),
  (.slice 378 380 [⟨(89/48),(67/36),false,1,1,0⟩],(1/21)),
  (.early 380 387,(1/21)),
  (.early 387 400,(5/126))]

theorem cover_168_189_190_289_290 : Covered ⟨168,189,190,289,290⟩ :=
  covers_of_list (D:=502) (target:=false) (xs:=data_cover_168_189_190_289_290)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_290_291 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [393, 399, 399, 399, 399, 399],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.early 378 393,(6/139)),
  (.early 393 399,(5/139))]

theorem cover_168_188_189_290_291 : Covered ⟨168,188,189,290,291⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_290_291)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_168_188_189_291_292 : List (Row×ℚ) := [
  (.mass 376,(6/139)),
  (.window 0 [398, 398, 398, 398, 398, 398],(1/139)),
  (.slice 376 378 [⟨(157/84),(118/63),false,1,1,0⟩],(6/139)),
  (.early 378 398,(6/139))]

theorem cover_168_188_189_291_292 : Covered ⟨168,188,189,291,292⟩ :=
  covers_of_list (D:=503) (target:=false) (xs:=data_cover_168_188_189_291_292)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
