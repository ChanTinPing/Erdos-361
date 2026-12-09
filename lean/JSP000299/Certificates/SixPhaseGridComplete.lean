import JSP000299.Certificates.SixPhaseBatch00
import JSP000299.Certificates.SixPhaseBatch01
import JSP000299.Certificates.SixPhaseBatch02
import JSP000299.Certificates.SixPhaseBatch03
import JSP000299.Certificates.SixPhaseBatch04
import JSP000299.Certificates.SixPhaseBatch05
import JSP000299.Certificates.SixPhaseBatch06
import JSP000299.Certificates.SixPhaseBatch07
import JSP000299.Certificates.SixPhaseBatch08
import JSP000299.Certificates.SixPhaseBatch09
import JSP000299.Certificates.SixPhaseBatch10
import JSP000299.Certificates.SixPhaseBatch11
import JSP000299.Certificates.SixPhaseBatch12
import JSP000299.Certificates.SixPhaseBatch13
import JSP000299.Certificates.SixPhaseBatch14
import JSP000299.Certificates.SixPhaseBatch15
import JSP000299.Certificates.SixPhaseBatch16
import JSP000299.Certificates.SixPhaseBatch17
import JSP000299.Certificates.SixPhaseBatch18
import JSP000299.Certificates.SixPhaseBatch19
import JSP000299.Certificates.SixPhaseRealized
import JSP000299.Certificates.LastCrossingAssembly

open Filter Topology
open scoped BigOperators

namespace JSP000299.Certificates.FiveSeven
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def stepOneSix : SixPhaseGrid 50 1 where
  boundary := ![(2 / 3), (1801 / 2700), (901 / 1350), (601 / 900), (451 / 675), (361 / 540), (301 / 450), (1807 / 2700), (452 / 675), (67 / 100), (181 / 270), (1811 / 2700), (151 / 225), (1813 / 2700), (907 / 1350), (121 / 180), (454 / 675), (1817 / 2700), (101 / 150), (1819 / 2700), (91 / 135), (607 / 900), (911 / 1350), (1823 / 2700), (152 / 225), (73 / 108), (913 / 1350), (203 / 300), (457 / 675), (1829 / 2700), (61 / 90), (1831 / 2700), (458 / 675), (611 / 900), (917 / 1350), (367 / 540), (17 / 25), (1837 / 2700), (919 / 1350), (613 / 900), (92 / 135), (1841 / 2700), (307 / 450), (1843 / 2700), (461 / 675), (41 / 60), (923 / 1350), (1847 / 2700), (154 / 225), (1849 / 2700), (37 / 54)]
  checked i := by
    intro A S r F hl hr p src hP hM hT
    fin_cases i
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase000_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase001_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase002_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase003_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase004_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase005_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase006_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase007_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase008_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase009_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase010_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase011_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase012_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase013_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase014_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase015_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase016_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase017_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase018_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase019_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase020_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase021_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase022_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase023_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase024_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase025_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase026_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase027_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase028_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase029_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase030_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase031_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase032_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase033_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase034_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase035_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase036_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase037_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase038_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase039_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase040_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase041_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase042_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase043_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase044_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase045_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase046_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase047_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase048_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase049_upper hl hr p src (hP 8 (by decide)) hM hT

def stepTwoSix : SixPhaseGrid 50 2 where
  boundary := ![(2 / 3), (6601 / 9900), (3301 / 4950), (2201 / 3300), (1651 / 2475), (1321 / 1980), (367 / 550), (6607 / 9900), (1652 / 2475), (2203 / 3300), (661 / 990), (601 / 900), (551 / 825), (6613 / 9900), (3307 / 4950), (147 / 220), (1654 / 2475), (6617 / 9900), (1103 / 1650), (6619 / 9900), (331 / 495), (2207 / 3300), (301 / 450), (6623 / 9900), (184 / 275), (265 / 396), (3313 / 4950), (2209 / 3300), (1657 / 2475), (6629 / 9900), (221 / 330), (6631 / 9900), (1658 / 2475), (67 / 100), (3317 / 4950), (1327 / 1980), (553 / 825), (6637 / 9900), (3319 / 4950), (2213 / 3300), (332 / 495), (6641 / 9900), (369 / 550), (6643 / 9900), (151 / 225), (443 / 660), (3323 / 4950), (6647 / 9900), (554 / 825), (6649 / 9900), (133 / 198)]
  checked i := by
    intro A S r F hl hr p src hP hM hT
    fin_cases i
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase050_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase051_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase052_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase053_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase054_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase055_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase056_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase057_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase058_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase059_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase060_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase061_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase062_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase063_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase064_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase065_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase066_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase067_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase068_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase069_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase070_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase071_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase072_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase073_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase074_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase075_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase076_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase077_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase078_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase079_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase080_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase081_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase082_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase083_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase084_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase085_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase086_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase087_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase088_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase089_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase090_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase091_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase092_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase093_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase094_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase095_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase096_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase097_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase098_upper hl hr p src (hP 8 (by decide)) hM hT
    · exact (phase_mass (Q:=8) (by decide) 6 hT) ▸ sixPhase099_upper hl hr p src (hP 8 (by decide)) hM hT


theorem six_exception_of_actual : LastCrossingBranch (fun A => 2/3≤A ∧ A≤37/54) :=
  six_exception_of_checked_grid stepOneSix stepTwoSix rfl rfl rfl rfl

#print axioms six_exception_of_actual
end JSP000299.Certificates.FiveSeven
