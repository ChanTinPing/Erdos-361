import JSP000299.Certificates.LastCrossingThreeMiddleList

namespace JSP000299.Certificates.LastCrossingThreeBoxes
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def data_cover_84_93_94_155_156 : List (Row×ℚ) := [
  (.mass 186,(1/3)),
  (.window 1 [0, 0, 97],(1/3)),
  (.window 0 [5, 157, 157, 186],(1/3)),
  (.slice 0 5 [],(1/3)),
  (.mono 97 98,(1/3)),
  (.slice 155 157 [],(2/3)),
  (.slice 250 252 [],(2/3)),
  (.slice 252 253 [],(1))]

theorem cover_84_93_94_155_156 : Covered ⟨84,93,94,155,156⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_155_156)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_156_157 : List (Row×ℚ) := [
  (.window 0 [154, 159, 159, 159, 219],(1/8)),
  (.window 0 [0, 0, 160],(1/6)),
  (.window 1 [0, 0, 96],(1/3)),
  (.slice 93 96 [],(1/3)),
  (.mono 154 156,(1/8)),
  (.mono 219 247,(1/8)),
  (.slice 156 159 [],(13/24)),
  (.slice 159 160 [],(1/6)),
  (.slice 252 253 [],(17/24))]

theorem cover_84_93_94_156_157 : Covered ⟨84,93,94,156,157⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_156_157)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_155_156 : List (Row×ℚ) := [
  (.window 1 [97, 97, 97, 152],(1/8)),
  (.window 0 [0, 0, 158],(7/24)),
  (.window 1 [0, 0, 97],(5/24)),
  (.slice 94 97 [⟨(251/84),(377/126),false,1,0,0⟩],(7/12)),
  (.mono 152 155,(1/8)),
  (.slice 155 158 [],(7/24))]

theorem cover_84_94_95_155_156 : Covered ⟨84,94,95,155,156⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_155_156)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_156_157 : List (Row×ℚ) := [
  (.window 1 [96, 96, 96, 154],(1/8)),
  (.window 0 [0, 0, 158],(7/24)),
  (.window 1 [0, 0, 96],(5/24)),
  (.slice 94 96 [⟨(251/84),(377/126),false,1,0,0⟩],(7/12)),
  (.mono 154 156,(1/8)),
  (.slice 156 158 [],(7/24))]

theorem cover_84_94_95_156_157 : Covered ⟨84,94,95,156,157⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_156_157)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_157_158 : List (Row×ℚ) := [
  (.window 0 [154, 159, 159, 159, 219],(1/8)),
  (.window 0 [0, 0, 160],(1/6)),
  (.window 1 [0, 0, 95],(1/3)),
  (.slice 93 95 [],(1/3)),
  (.mono 154 157,(1/8)),
  (.mono 219 247,(1/8)),
  (.slice 157 159 [],(13/24)),
  (.slice 159 160 [],(1/6)),
  (.slice 252 253 [],(17/24))]

theorem cover_84_93_94_157_158 : Covered ⟨84,93,94,157,158⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_157_158)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_93_94_158_159 : List (Row×ℚ) := [
  (.window 0 [154, 159, 159, 159, 219],(1/8)),
  (.window 0 [0, 0, 160],(1/6)),
  (.window 1 [0, 0, 94],(1/3)),
  (.slice 93 94 [],(1/3)),
  (.mono 154 158,(1/8)),
  (.mono 219 247,(1/8)),
  (.slice 158 159 [],(13/24)),
  (.slice 159 160 [],(1/6)),
  (.slice 252 253 [],(17/24))]

theorem cover_84_93_94_158_159 : Covered ⟨84,93,94,158,159⟩ :=
  covers_of_list (D:=253) (target:=true) (xs:=data_cover_84_93_94_158_159)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def data_cover_84_94_95_157_158 : List (Row×ℚ) := [
  (.window 0 [157, 157, 157, 158, 220],(1/8)),
  (.window 0 [0, 0, 158],(1/6)),
  (.window 1 [0, 0, 95],(1/3)),
  (.slice 94 95 [⟨(251/84),(377/126),false,1,0,0⟩],(1/3)),
  (.slice 157 158 [],(7/24)),
  (.mono 220 251,(1/8)),
  (.slice 251 252 [],(1/4))]

theorem cover_84_94_95_157_158 : Covered ⟨84,94,95,157,158⟩ :=
  covers_of_list (D:=252) (target:=true) (xs:=data_cover_84_94_95_157_158)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end JSP000299.Certificates.LastCrossingThreeBoxes
