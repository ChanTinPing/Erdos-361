import JSP000299.ThirdCrossingCoarseDual
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

namespace JSP000299.ThirdCrossing

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/- Numerical weights were proposed by a floating LP then exact-checked
with fractions. The following closed per-index statements are checked
again by Lean's kernel, with no native_decide. -/

def arcWeights4 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,25,0,0,0,80,0,16]
  | 0, false, true => ![0,0,35,0,0,0,120,24,0]
  | 0, true, false => ![0,0,175,0,0,0,0,240,336]
  | 0, true, true => ![0,0,13,0,4,0,64,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights4_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 4 (i.val+2) b3 b4 (arcWeights4 i b3 b4) := by
  decide +kernel

def arcWeights6 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,11,0,0,0,28,0,8]
  | 0, false, true => ![0,0,61,0,0,0,168,48,0]
  | 0, true, false => ![0,0,299,0,0,0,0,336,528]
  | 0, true, true => ![0,0,11,0,4,0,48,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights6_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 6 (i.val+3) b3 b4 (arcWeights6 i b3 b4) := by
  decide +kernel

def arcWeights7 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,213,0,0,0,1008,0,112]
  | 0, false, true => ![0,0,9,0,0,28,84,0,0]
  | 0, true, false => ![0,0,2,0,0,0,0,3,4]
  | 0, true, true => ![0,0,9,0,0,28,84,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights7_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 7 (i.val+3) b3 b4 (arcWeights7 i b3 b4) := by
  decide +kernel

def arcWeights8 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,21,0,0,0,48,0,16]
  | 0, false, true => ![0,0,29,0,0,0,72,24,0]
  | 0, true, false => ![0,0,47,0,0,0,0,48,80]
  | 0, true, true => ![0,0,31,0,12,0,128,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights8_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 8 (i.val+4) b3 b4 (arcWeights8 i b3 b4) := by
  decide +kernel

def arcWeights9 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,223,0,0,0,792,0,144]
  | 0, false, true => ![0,0,26,0,0,0,99,18,0]
  | 0, true, false => ![0,0,103,0,0,0,0,132,192]
  | 0, true, true => ![0,0,13,0,4,0,72,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights9_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 9 (i.val+4) b3 b4 (arcWeights9 i b3 b4) := by
  decide +kernel

def arcWeights10 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,2,0,0,5,20,0,0]
  | 0, false, true => ![0,0,2,0,0,5,20,0,0]
  | 0, true, false => ![0,0,0,0,0,401,0,180,112]
  | 0, true, true => ![0,0,0,0,0,137,140,24,0]
  | 1, false, false => ![0,0,41,0,0,0,88,0,32]
  | 1, false, true => ![0,0,113,0,0,0,264,96,0]
  | 1, true, false => ![0,0,547,0,0,0,0,528,912]
  | 1, true, true => ![0,0,5,0,2,0,20,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights10_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 10 (i.val+4) b3 b4 (arcWeights10 i b3 b4) := by
  decide +kernel

def arcWeights11 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,755,0,0,0,2288,0,528]
  | 0, false, true => ![0,0,175,0,0,0,572,132,0]
  | 0, true, false => ![0,0,67,0,0,0,0,78,120]
  | 0, true, true => ![0,0,35,0,12,0,176,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights11_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 11 (i.val+5) b3 b4 (arcWeights11 i b3 b4) := by
  decide +kernel

def arcWeights12 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,55,0,0,0,240,0,32]
  | 0, false, true => ![0,0,155,0,0,0,720,96,0]
  | 0, true, false => ![0,0,175,0,0,0,0,240,336]
  | 0, true, true => ![0,0,25,0,0,96,240,0,0]
  | 1, false, false => ![0,0,101,0,0,0,208,0,80]
  | 1, false, true => ![0,0,139,0,0,0,312,120,0]
  | 1, true, false => ![0,0,671,0,0,0,0,624,1104]
  | 1, true, true => ![0,0,49,0,20,0,192,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights12_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 12 (i.val+5) b3 b4 (arcWeights12 i b3 b4) := by
  decide +kernel

def arcWeights13 (i : Fin 1) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,285,0,0,0,780,0,208]
  | 0, false, true => ![0,0,395,0,0,0,1170,312,0]
  | 0, true, false => ![0,0,55,0,0,0,0,60,96]
  | 0, true, true => ![0,0,11,0,4,0,52,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights13_valid :
    ∀ i : Fin 1, ∀ b3 b4 : Bool, CoarseDualValid 13 (i.val+6) b3 b4 (arcWeights13 i b3 b4) := by
  decide +kernel

def arcWeights14 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,519,0,0,0,1904,0,336]
  | 0, false, true => ![0,0,121,0,0,0,476,84,0]
  | 0, true, false => ![0,0,649,0,0,0,0,816,1200]
  | 0, true, true => ![0,0,39,0,12,0,224,0,0]
  | 1, false, false => ![0,0,5,0,0,0,10,0,4]
  | 1, false, true => ![0,0,55,0,0,0,120,48,0]
  | 1, true, false => ![0,0,265,0,0,0,0,240,432]
  | 1, true, true => ![0,0,29,0,12,0,112,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights14_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 14 (i.val+6) b3 b4 (arcWeights14 i b3 b4) := by
  decide +kernel

def arcWeights15 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,151,0,0,0,760,0,80]
  | 0, false, true => ![0,0,3,0,0,10,30,0,0]
  | 0, true, false => ![0,0,319,0,0,0,0,456,624]
  | 0, true, true => ![0,0,3,0,0,10,30,0,0]
  | 1, false, false => ![0,0,1601,0,0,0,4080,0,1200]
  | 1, false, true => ![0,0,123,0,0,0,340,100,0]
  | 1, true, false => ![0,0,49,0,0,0,0,51,84]
  | 1, true, true => ![0,0,53,0,20,0,240,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights15_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 15 (i.val+6) b3 b4 (arcWeights15 i b3 b4) := by
  decide +kernel

def arcWeights16 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,373,0,0,0,1216,0,256]
  | 0, false, true => ![0,0,1039,0,0,0,3648,768,0]
  | 0, true, false => ![0,0,773,0,0,0,0,912,1392]
  | 0, true, true => ![0,0,3,0,1,0,16,0,0]
  | 1, false, false => ![0,0,139,0,0,0,272,0,112]
  | 1, false, true => ![0,0,191,0,0,0,408,168,0]
  | 1, true, false => ![0,0,919,0,0,0,0,816,1488]
  | 1, true, true => ![0,0,67,0,28,0,256,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights16_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 16 (i.val+7) b3 b4 (arcWeights16 i b3 b4) := by
  decide +kernel

def arcWeights17 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,451,0,0,0,1904,0,272]
  | 0, false, true => ![0,0,317,0,0,0,1428,204,0]
  | 0, true, false => ![0,0,127,0,0,0,0,168,240]
  | 0, true, true => ![0,0,49,0,0,204,476,0,0]
  | 1, false, false => ![0,0,1069,0,0,0,2584,0,816]
  | 1, false, true => ![0,0,123,0,0,0,323,102,0]
  | 1, true, false => ![0,0,227,0,0,0,0,228,384]
  | 1, true, true => ![0,0,31,0,12,0,136,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights17_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 17 (i.val+7) b3 b4 (arcWeights17 i b3 b4) := by
  decide +kernel

def arcWeights18 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,49,0,0,144,504,0,0]
  | 0, false, true => ![0,0,49,0,0,144,504,0,0]
  | 0, true, false => ![0,0,751,0,0,0,0,1104,1488]
  | 0, true, true => ![0,0,0,0,0,43,42,7,0]
  | 1, false, false => ![0,0,337,0,0,0,1008,0,240]
  | 1, false, true => ![0,0,13,0,0,0,42,10,0]
  | 1, true, false => ![0,0,299,0,0,0,0,336,528]
  | 1, true, true => ![0,0,57,0,20,0,288,0,0]
  | 2, false, false => ![0,0,79,0,0,0,152,0,64]
  | 2, false, true => ![0,0,217,0,0,0,456,192,0]
  | 2, true, false => ![0,0,1043,0,0,0,0,912,1680]
  | 2, true, true => ![0,0,19,0,8,0,72,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights18_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 18 (i.val+7) b3 b4 (arcWeights18 i b3 b4) := by
  decide +kernel

def arcWeights19 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,469,0,0,0,1748,0,304]
  | 0, false, true => ![0,0,328,0,0,0,1311,228,0]
  | 0, true, false => ![0,0,443,0,0,0,0,552,816]
  | 0, true, true => ![0,0,13,0,4,0,76,0,0]
  | 1, false, false => ![0,0,393,0,0,0,912,0,304]
  | 1, false, true => ![0,0,271,0,0,0,684,228,0]
  | 1, true, false => ![0,0,43,0,0,0,0,42,72]
  | 1, true, true => ![0,0,71,0,28,0,304,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights19_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 19 (i.val+8) b3 b4 (arcWeights19 i b3 b4) := by
  decide +kernel

def arcWeights20 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,85,0,0,0,400,0,48]
  | 0, false, true => ![0,0,4,0,0,15,40,0,0]
  | 0, true, false => ![0,0,175,0,0,0,0,240,336]
  | 0, true, true => ![0,0,4,0,0,15,40,0,0]
  | 1, false, false => ![0,0,657,0,0,0,1840,0,480]
  | 1, false, true => ![0,0,607,0,0,0,1840,480,0]
  | 1, true, false => ![0,0,1021,0,0,0,0,1104,1776]
  | 1, true, true => ![0,0,33,0,12,0,160,0,0]
  | 2, false, false => ![0,0,59,0,0,0,112,0,48]
  | 2, false, true => ![0,0,27,0,0,0,56,24,0]
  | 2, true, false => ![0,0,389,0,0,0,0,336,624]
  | 2, true, true => ![0,0,85,0,36,0,320,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights20_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 20 (i.val+8) b3 b4 (arcWeights20 i b3 b4) := by
  decide +kernel

def arcWeights21 (i : Fin 2) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,165,0,0,0,560,0,112]
  | 0, false, true => ![0,0,115,0,0,0,420,84,0]
  | 0, true, false => ![0,0,505,0,0,0,0,600,912]
  | 0, true, true => ![0,0,61,0,20,0,336,0,0]
  | 1, false, false => ![0,0,215,0,0,0,483,0,168]
  | 1, false, true => ![0,0,395,0,0,0,966,336,0]
  | 1, true, false => ![0,0,289,0,0,0,0,276,480]
  | 1, true, true => ![0,0,5,0,2,0,21,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights21_valid :
    ∀ i : Fin 2, ∀ b3 b4 : Bool, CoarseDualValid 21 (i.val+9) b3 b4 (arcWeights21 i b3 b4) := by
  decide +kernel

def arcWeights22 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,573,0,0,0,2376,0,352]
  | 0, false, true => ![0,0,1609,0,0,0,7128,1056,0]
  | 0, true, false => ![0,0,111,0,0,0,0,144,208]
  | 0, true, true => ![0,0,7,0,2,0,44,0,0]
  | 1, false, false => ![0,0,1655,0,0,0,4400,0,1232]
  | 1, false, true => ![0,0,1145,0,0,0,3300,924,0]
  | 1, true, false => ![0,0,1145,0,0,0,0,1200,1968]
  | 1, true, true => ![0,0,75,0,28,0,352,0,0]
  | 2, false, false => ![0,0,49,0,0,0,92,0,40]
  | 2, false, true => ![0,0,269,0,0,0,552,240,0]
  | 2, true, false => ![0,0,1291,0,0,0,0,1104,2064]
  | 2, true, true => ![0,0,47,0,20,0,176,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights22_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 22 (i.val+9) b3 b4 (arcWeights22 i b3 b4) := by
  decide +kernel

def arcWeights23 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,2079,0,0,0,10672,0,1104]
  | 0, false, true => ![0,0,27,0,0,92,276,0,0]
  | 0, true, false => ![0,0,247,0,0,0,0,348,480]
  | 0, true, true => ![0,0,27,0,0,92,276,0,0]
  | 1, false, false => ![0,0,525,0,0,0,1656,0,368]
  | 1, false, true => ![0,0,365,0,0,0,1242,276,0]
  | 1, true, false => ![0,0,63,0,0,0,0,72,112]
  | 1, true, true => ![0,0,35,0,12,0,184,0,0]
  | 2, false, false => ![0,0,4205,0,0,0,9200,0,3312]
  | 2, false, true => ![0,0,965,0,0,0,2300,828,0]
  | 2, true, false => ![0,0,80,0,0,0,0,75,132]
  | 2, true, true => ![0,0,89,0,36,0,368,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights23_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 23 (i.val+9) b3 b4 (arcWeights23 i b3 b4) := by
  decide +kernel

def arcWeights24 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,185,0,0,0,696,0,120]
  | 0, false, true => ![0,0,115,0,0,0,464,80,0]
  | 0, true, false => ![0,0,1123,0,0,0,0,1392,2064]
  | 0, true, true => ![0,0,65,0,20,0,384,0,0]
  | 1, false, false => ![0,0,339,0,0,0,864,0,256]
  | 1, false, true => ![0,0,937,0,0,0,2592,768,0]
  | 1, true, false => ![0,0,47,0,0,0,0,48,80]
  | 1, true, true => ![0,0,21,0,8,0,96,0,0]
  | 2, false, false => ![0,0,215,0,0,0,400,0,176]
  | 2, false, true => ![0,0,295,0,0,0,600,264,0]
  | 2, true, false => ![0,0,1415,0,0,0,0,1200,2256]
  | 2, true, true => ![0,0,103,0,44,0,384,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights24_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 24 (i.val+10) b3 b4 (arcWeights24 i b3 b4) := by
  decide +kernel

def arcWeights25 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,137,0,0,0,620,0,80]
  | 0, false, true => ![0,0,1,0,0,4,10,0,0]
  | 0, true, false => ![0,0,139,0,0,0,0,186,264]
  | 0, true, true => ![0,0,1,0,0,4,10,0,0]
  | 1, false, false => ![0,0,3901,0,0,0,11600,0,2800]
  | 1, false, true => ![0,0,2707,0,0,0,8700,2100,0]
  | 1, true, false => ![0,0,629,0,0,0,0,696,1104]
  | 1, true, true => ![0,0,79,0,28,0,400,0,0]
  | 2, false, false => ![0,0,2523,0,0,0,5400,0,2000]
  | 2, false, true => ![0,0,868,0,0,0,2025,750,0]
  | 2, true, false => ![0,0,39,0,0,0,0,36,64]
  | 2, true, true => ![0,0,49,0,20,0,200,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights25_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 25 (i.val+10) b3 b4 (arcWeights25 i b3 b4) := by
  decide +kernel

def arcWeights26 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,463,0,0,0,1612,0,312]
  | 0, false, true => ![0,0,861,0,0,0,3224,624,0]
  | 0, true, false => ![0,0,1247,0,0,0,0,1488,2256]
  | 0, true, true => ![0,0,37,0,12,0,208,0,0]
  | 1, false, false => ![0,0,2451,0,0,0,6032,0,1872]
  | 1, false, true => ![0,0,141,0,0,0,377,117,0]
  | 1, true, false => ![0,0,1393,0,0,0,0,1392,2352]
  | 1, true, true => ![0,0,93,0,36,0,416,0,0]
  | 2, false, false => ![0,0,39,0,0,0,72,0,32]
  | 2, false, true => ![0,0,107,0,0,0,216,96,0]
  | 2, true, false => ![0,0,171,0,0,0,0,144,272]
  | 2, true, true => ![0,0,7,0,3,0,26,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights26_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 26 (i.val+11) b3 b4 (arcWeights26 i b3 b4) := by
  decide +kernel

def arcWeights27 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,1159,0,0,0,4752,0,720]
  | 0, false, true => ![0,0,271,0,0,0,1188,180,0]
  | 0, true, false => ![0,0,103,0,0,0,0,132,192]
  | 0, true, true => ![0,0,69,0,20,0,432,0,0]
  | 1, false, false => ![0,0,197,0,0,0,558,0,144]
  | 1, false, true => ![0,0,91,0,0,0,279,72,0]
  | 1, true, false => ![0,0,691,0,0,0,0,744,1200]
  | 1, true, true => ![0,0,11,0,4,0,54,0,0]
  | 2, false, false => ![0,0,5963,0,0,0,12528,0,4752]
  | 2, false, true => ![0,0,1367,0,0,0,3132,1188,0]
  | 2, true, false => ![0,0,191,0,0,0,0,174,312]
  | 2, true, true => ![0,0,107,0,44,0,432,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights27_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 27 (i.val+11) b3 b4 (arcWeights27 i b3 b4) := by
  decide +kernel

def arcWeights28 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,115,0,0,0,560,0,64]
  | 0, false, true => ![0,0,121,0,0,448,1232,0,0]
  | 0, true, false => ![0,0,175,0,0,0,0,240,336]
  | 0, true, true => ![0,0,121,0,0,448,1232,0,0]
  | 1, false, false => ![0,0,1131,0,0,0,3696,0,784]
  | 1, false, true => ![0,0,787,0,0,0,2772,588,0]
  | 1, true, false => ![0,0,457,0,0,0,0,528,816]
  | 1, true, true => ![0,0,83,0,28,0,448,0,0]
  | 2, false, false => ![0,0,1453,0,0,0,3472,0,1120]
  | 2, false, true => ![0,0,4009,0,0,0,10416,3360,0]
  | 2, true, false => ![0,0,1517,0,0,0,0,1488,2544]
  | 2, true, true => ![0,0,51,0,20,0,224,0,0]
  | 3, false, false => ![0,0,253,0,0,0,464,0,208]
  | 3, false, true => ![0,0,347,0,0,0,696,312,0]
  | 3, true, false => ![0,0,1663,0,0,0,0,1392,2640]
  | 3, true, true => ![0,0,121,0,52,0,448,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights28_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 28 (i.val+11) b3 b4 (arcWeights28 i b3 b4) := by
  decide +kernel

def arcWeights29 (i : Fin 3) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,2145,0,0,0,8120,0,1392]
  | 0, false, true => ![0,0,250,0,0,0,1015,174,0]
  | 0, true, false => ![0,0,85,0,0,0,0,105,156]
  | 0, true, true => ![0,0,39,0,12,0,232,0,0]
  | 1, false, false => ![0,0,1877,0,0,0,5104,0,1392]
  | 1, false, true => ![0,0,433,0,0,0,1276,348,0]
  | 1, true, false => ![0,0,251,0,0,0,0,264,432]
  | 1, true, true => ![0,0,97,0,36,0,464,0,0]
  | 2, false, false => ![0,0,1739,0,0,0,3596,0,1392]
  | 2, false, true => ![0,0,797,0,0,0,1798,696,0]
  | 2, true, false => ![0,0,413,0,0,0,0,372,672]
  | 2, true, true => ![0,0,29,0,12,0,116,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights29_valid :
    ∀ i : Fin 3, ∀ b3 b4 : Bool, CoarseDualValid 29 (i.val+12) b3 b4 (arcWeights29 i b3 b4) := by
  decide +kernel

def arcWeights30 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,671,0,0,0,2960,0,400]
  | 0, false, true => ![0,0,118,0,0,0,555,75,0]
  | 0, true, false => ![0,0,1349,0,0,0,0,1776,2544]
  | 0, true, true => ![0,0,6,0,0,25,60,0,0]
  | 1, false, false => ![0,0,271,0,0,0,840,0,192]
  | 1, false, true => ![0,0,251,0,0,0,840,192,0]
  | 1, true, false => ![0,0,299,0,0,0,0,336,528]
  | 1, true, true => ![0,0,23,0,8,0,120,0,0]
  | 2, false, false => ![0,0,103,0,0,0,240,0,80]
  | 2, false, true => ![0,0,71,0,0,0,180,60,0]
  | 2, true, false => ![0,0,547,0,0,0,0,528,912]
  | 2, true, true => ![0,0,111,0,44,0,480,0,0]
  | 3, false, false => ![0,0,17,0,0,0,31,0,14]
  | 3, false, true => ![0,0,373,0,0,0,744,336,0]
  | 3, true, false => ![0,0,1787,0,0,0,0,1488,2832]
  | 3, true, true => ![0,0,65,0,28,0,240,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights30_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 30 (i.val+12) b3 b4 (arcWeights30 i b3 b4) := by
  decide +kernel

def arcWeights31 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,933,0,0,0,4836,0,496]
  | 0, false, true => ![0,0,9,0,0,31,93,0,0]
  | 0, true, false => ![0,0,223,0,0,0,0,312,432]
  | 0, true, true => ![0,0,9,0,0,31,93,0,0]
  | 1, false, false => ![0,0,5179,0,0,0,18352,0,3472]
  | 1, false, true => ![0,0,3613,0,0,0,13764,2604,0]
  | 1, true, false => ![0,0,371,0,0,0,0,444,672]
  | 1, true, true => ![0,0,87,0,28,0,496,0,0]
  | 2, false, false => ![0,0,661,0,0,0,1736,0,496]
  | 2, false, true => ![0,0,457,0,0,0,1302,372,0]
  | 2, true, false => ![0,0,815,0,0,0,0,840,1392]
  | 2, true, true => ![0,0,53,0,20,0,248,0,0]
  | 3, false, false => ![0,0,8025,0,0,0,16368,0,6448]
  | 3, false, true => ![0,0,5515,0,0,0,12276,4836,0]
  | 3, true, false => ![0,0,37,0,0,0,0,33,60]
  | 3, true, true => ![0,0,125,0,52,0,496,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights31_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 31 (i.val+12) b3 b4 (arcWeights31 i b3 b4) := by
  decide +kernel

def arcWeights32 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,409,0,0,0,1664,0,256]
  | 0, false, true => ![0,0,1147,0,0,0,4992,768,0]
  | 0, true, false => ![0,0,491,0,0,0,0,624,912]
  | 0, true, true => ![0,0,41,0,12,0,256,0,0]
  | 1, false, false => ![0,0,799,0,0,0,2368,0,576]
  | 1, false, true => ![0,0,739,0,0,0,2368,576,0]
  | 1, true, false => ![0,0,1619,0,0,0,0,1776,2832]
  | 1, true, true => ![0,0,101,0,36,0,512,0,0]
  | 2, false, false => ![0,0,1965,0,0,0,4480,0,1536]
  | 2, false, true => ![0,0,1805,0,0,0,4480,1536,0]
  | 2, true, false => ![0,0,1765,0,0,0,0,1680,2928]
  | 2, true, true => ![0,0,15,0,6,0,64,0,0]
  | 3, false, false => ![0,0,97,0,0,0,176,0,80]
  | 3, false, true => ![0,0,133,0,0,0,264,120,0]
  | 3, true, false => ![0,0,637,0,0,0,0,528,1008]
  | 3, true, true => ![0,0,139,0,60,0,512,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights32_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 32 (i.val+13) b3 b4 (arcWeights32 i b3 b4) := by
  decide +kernel

def arcWeights33 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,4607,0,0,0,21648,0,2640]
  | 0, false, true => ![0,0,169,0,0,660,1716,0,0]
  | 0, true, false => ![0,0,731,0,0,0,0,984,1392]
  | 0, true, true => ![0,0,169,0,0,660,1716,0,0]
  | 1, false, false => ![0,0,128,0,0,0,429,0,88]
  | 1, false, true => ![0,0,713,0,0,0,2574,528,0]
  | 1, true, false => ![0,0,67,0,0,0,0,78,120]
  | 1, true, true => ![0,0,6,0,2,0,33,0,0]
  | 2, false, false => ![0,0,2555,0,0,0,6512,0,1936]
  | 2, false, true => ![0,0,1765,0,0,0,4884,1452,0]
  | 2, true, false => ![0,0,877,0,0,0,0,888,1488]
  | 2, true, true => ![0,0,115,0,44,0,528,0,0]
  | 3, false, false => ![0,0,655,0,0,0,1320,0,528]
  | 3, false, true => ![0,0,25,0,0,0,55,22,0]
  | 3, true, false => ![0,0,475,0,0,0,0,420,768]
  | 3, true, true => ![0,0,67,0,28,0,264,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights33_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 33 (i.val+13) b3 b4 (arcWeights33 i b3 b4) := by
  decide +kernel

def arcWeights34 (i : Fin 4) (b3 b4 : Bool) : Fin 9 → ℕ :=
  match i.val, b3, b4 with
  | 0, false, false => ![0,0,2933,0,0,0,11152,0,1904]
  | 0, false, true => ![0,0,2051,0,0,0,8364,1428,0]
  | 0, true, false => ![0,0,1597,0,0,0,0,1968,2928]
  | 0, true, true => ![0,0,91,0,28,0,544,0,0]
  | 1, false, false => ![0,0,465,0,0,0,1326,0,340]
  | 1, false, true => ![0,0,5155,0,0,0,15912,4080,0]
  | 1, true, false => ![0,0,581,0,0,0,0,624,1008]
  | 1, true, true => ![0,0,55,0,20,0,272,0,0]
  | 2, false, false => ![0,0,4499,0,0,0,10064,0,3536]
  | 2, false, true => ![0,0,1549,0,0,0,3774,1326,0]
  | 2, true, false => ![0,0,1889,0,0,0,0,1776,3120]
  | 2, true, true => ![0,0,129,0,52,0,544,0,0]
  | 3, false, false => ![0,0,155,0,0,0,280,0,128]
  | 3, false, true => ![0,0,425,0,0,0,840,384,0]
  | 3, true, false => ![0,0,2035,0,0,0,0,1680,3216]
  | 3, true, true => ![0,0,37,0,16,0,136,0,0]
  | _, _, _ => fun _ => 0

theorem arcWeights34_valid :
    ∀ i : Fin 4, ∀ b3 b4 : Bool, CoarseDualValid 34 (i.val+14) b3 b4 (arcWeights34 i b3 b4) := by
  decide +kernel

theorem exists_coarse_arc_dual (m v : ℕ) (b3 b4 : Bool)
    (hm0 : 3≤m) (hm1 : m≤34) (hm5 : m≠5)
    (hv0 : 12*m≤31*v) (hv1 : 2*v≤m) :
    ∃ w : Fin 9→ℕ, CoarseDualValid m v b3 b4 w := by
  interval_cases m
  · omega
  · let i : Fin 1 := ⟨v-2, by omega⟩
    have he : i.val+2=v := by dsimp only [i]; omega
    refine ⟨arcWeights4 i b3 b4, ?_⟩
    simpa only [he] using arcWeights4_valid i b3 b4
  · omega
  · let i : Fin 1 := ⟨v-3, by omega⟩
    have he : i.val+3=v := by dsimp only [i]; omega
    refine ⟨arcWeights6 i b3 b4, ?_⟩
    simpa only [he] using arcWeights6_valid i b3 b4
  · let i : Fin 1 := ⟨v-3, by omega⟩
    have he : i.val+3=v := by dsimp only [i]; omega
    refine ⟨arcWeights7 i b3 b4, ?_⟩
    simpa only [he] using arcWeights7_valid i b3 b4
  · let i : Fin 1 := ⟨v-4, by omega⟩
    have he : i.val+4=v := by dsimp only [i]; omega
    refine ⟨arcWeights8 i b3 b4, ?_⟩
    simpa only [he] using arcWeights8_valid i b3 b4
  · let i : Fin 1 := ⟨v-4, by omega⟩
    have he : i.val+4=v := by dsimp only [i]; omega
    refine ⟨arcWeights9 i b3 b4, ?_⟩
    simpa only [he] using arcWeights9_valid i b3 b4
  · let i : Fin 2 := ⟨v-4, by omega⟩
    have he : i.val+4=v := by dsimp only [i]; omega
    refine ⟨arcWeights10 i b3 b4, ?_⟩
    simpa only [he] using arcWeights10_valid i b3 b4
  · let i : Fin 1 := ⟨v-5, by omega⟩
    have he : i.val+5=v := by dsimp only [i]; omega
    refine ⟨arcWeights11 i b3 b4, ?_⟩
    simpa only [he] using arcWeights11_valid i b3 b4
  · let i : Fin 2 := ⟨v-5, by omega⟩
    have he : i.val+5=v := by dsimp only [i]; omega
    refine ⟨arcWeights12 i b3 b4, ?_⟩
    simpa only [he] using arcWeights12_valid i b3 b4
  · let i : Fin 1 := ⟨v-6, by omega⟩
    have he : i.val+6=v := by dsimp only [i]; omega
    refine ⟨arcWeights13 i b3 b4, ?_⟩
    simpa only [he] using arcWeights13_valid i b3 b4
  · let i : Fin 2 := ⟨v-6, by omega⟩
    have he : i.val+6=v := by dsimp only [i]; omega
    refine ⟨arcWeights14 i b3 b4, ?_⟩
    simpa only [he] using arcWeights14_valid i b3 b4
  · let i : Fin 2 := ⟨v-6, by omega⟩
    have he : i.val+6=v := by dsimp only [i]; omega
    refine ⟨arcWeights15 i b3 b4, ?_⟩
    simpa only [he] using arcWeights15_valid i b3 b4
  · let i : Fin 2 := ⟨v-7, by omega⟩
    have he : i.val+7=v := by dsimp only [i]; omega
    refine ⟨arcWeights16 i b3 b4, ?_⟩
    simpa only [he] using arcWeights16_valid i b3 b4
  · let i : Fin 2 := ⟨v-7, by omega⟩
    have he : i.val+7=v := by dsimp only [i]; omega
    refine ⟨arcWeights17 i b3 b4, ?_⟩
    simpa only [he] using arcWeights17_valid i b3 b4
  · let i : Fin 3 := ⟨v-7, by omega⟩
    have he : i.val+7=v := by dsimp only [i]; omega
    refine ⟨arcWeights18 i b3 b4, ?_⟩
    simpa only [he] using arcWeights18_valid i b3 b4
  · let i : Fin 2 := ⟨v-8, by omega⟩
    have he : i.val+8=v := by dsimp only [i]; omega
    refine ⟨arcWeights19 i b3 b4, ?_⟩
    simpa only [he] using arcWeights19_valid i b3 b4
  · let i : Fin 3 := ⟨v-8, by omega⟩
    have he : i.val+8=v := by dsimp only [i]; omega
    refine ⟨arcWeights20 i b3 b4, ?_⟩
    simpa only [he] using arcWeights20_valid i b3 b4
  · let i : Fin 2 := ⟨v-9, by omega⟩
    have he : i.val+9=v := by dsimp only [i]; omega
    refine ⟨arcWeights21 i b3 b4, ?_⟩
    simpa only [he] using arcWeights21_valid i b3 b4
  · let i : Fin 3 := ⟨v-9, by omega⟩
    have he : i.val+9=v := by dsimp only [i]; omega
    refine ⟨arcWeights22 i b3 b4, ?_⟩
    simpa only [he] using arcWeights22_valid i b3 b4
  · let i : Fin 3 := ⟨v-9, by omega⟩
    have he : i.val+9=v := by dsimp only [i]; omega
    refine ⟨arcWeights23 i b3 b4, ?_⟩
    simpa only [he] using arcWeights23_valid i b3 b4
  · let i : Fin 3 := ⟨v-10, by omega⟩
    have he : i.val+10=v := by dsimp only [i]; omega
    refine ⟨arcWeights24 i b3 b4, ?_⟩
    simpa only [he] using arcWeights24_valid i b3 b4
  · let i : Fin 3 := ⟨v-10, by omega⟩
    have he : i.val+10=v := by dsimp only [i]; omega
    refine ⟨arcWeights25 i b3 b4, ?_⟩
    simpa only [he] using arcWeights25_valid i b3 b4
  · let i : Fin 3 := ⟨v-11, by omega⟩
    have he : i.val+11=v := by dsimp only [i]; omega
    refine ⟨arcWeights26 i b3 b4, ?_⟩
    simpa only [he] using arcWeights26_valid i b3 b4
  · let i : Fin 3 := ⟨v-11, by omega⟩
    have he : i.val+11=v := by dsimp only [i]; omega
    refine ⟨arcWeights27 i b3 b4, ?_⟩
    simpa only [he] using arcWeights27_valid i b3 b4
  · let i : Fin 4 := ⟨v-11, by omega⟩
    have he : i.val+11=v := by dsimp only [i]; omega
    refine ⟨arcWeights28 i b3 b4, ?_⟩
    simpa only [he] using arcWeights28_valid i b3 b4
  · let i : Fin 3 := ⟨v-12, by omega⟩
    have he : i.val+12=v := by dsimp only [i]; omega
    refine ⟨arcWeights29 i b3 b4, ?_⟩
    simpa only [he] using arcWeights29_valid i b3 b4
  · let i : Fin 4 := ⟨v-12, by omega⟩
    have he : i.val+12=v := by dsimp only [i]; omega
    refine ⟨arcWeights30 i b3 b4, ?_⟩
    simpa only [he] using arcWeights30_valid i b3 b4
  · let i : Fin 4 := ⟨v-12, by omega⟩
    have he : i.val+12=v := by dsimp only [i]; omega
    refine ⟨arcWeights31 i b3 b4, ?_⟩
    simpa only [he] using arcWeights31_valid i b3 b4
  · let i : Fin 4 := ⟨v-13, by omega⟩
    have he : i.val+13=v := by dsimp only [i]; omega
    refine ⟨arcWeights32 i b3 b4, ?_⟩
    simpa only [he] using arcWeights32_valid i b3 b4
  · let i : Fin 4 := ⟨v-13, by omega⟩
    have he : i.val+13=v := by dsimp only [i]; omega
    refine ⟨arcWeights33 i b3 b4, ?_⟩
    simpa only [he] using arcWeights33_valid i b3 b4
  · let i : Fin 4 := ⟨v-14, by omega⟩
    have he : i.val+14=v := by dsimp only [i]; omega
    refine ⟨arcWeights34 i b3 b4, ?_⟩
    simpa only [he] using arcWeights34_valid i b3 b4

end JSP000299.ThirdCrossing
