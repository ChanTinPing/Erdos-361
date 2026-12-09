import JSP000299.S8.OriginalClosure
import JSP000299.S8.ThreeLayerFull

open Filter Topology
namespace JSP000299
open Certificates

theorem fifthCrossing_profileUpper :
    ∀ F : ℝ→ℝ, DeepSemigroupProfile F → F (59/140)≤1/10 :=
  fifthCrossing_profileUpper_of_three S8.threeLayers_score

theorem liminf_density_two_fifths_to_three_sevenths {c : ℝ} (h0 : 2/5≤c) (h1 : c≤3/7) :
    Filter.liminf (density c) atTop=benchmark c :=
  liminf_density_two_fifths_to_three_sevenths_of_profile fifthCrossing_profileUpper h0 h1

theorem liminf_density_fifth_crossing :
    Filter.liminf (density (59/140)) atTop=1/10 := by
  have H := liminf_density_two_fifths_to_three_sevenths (c:=59/140) (by norm_num) (by norm_num)
  rw [show benchmark (59/140)=1/10 by norm_num [benchmark,lowerHalf]] at H
  exact H

theorem liminf_density_fifth_crossing_reflected :
    Filter.liminf (density (81/140)) atTop=5/28 := by
  rw [liminf_density_reflect_cap (by norm_num) (by norm_num),
    show (1:ℝ)-81/140=59/140 by norm_num,liminf_density_fifth_crossing]
  norm_num

theorem liminf_density_to_three_sevenths {c : ℝ} (hc : 0<c) (h1 : c≤3/7) :
    Filter.liminf (density c) atTop=benchmark c := by
  by_cases H : c≤2/5
  · exact liminf_density_to_two_fifths hc H
  · exact liminf_density_two_fifths_to_three_sevenths (lt_of_not_ge H).le h1

theorem liminf_density_from_four_sevenths {c : ℝ} (hc : 4/7≤c) (h1 : c<1) :
    Filter.liminf (density c) atTop=benchmark c := by
  rw [liminf_density_reflect_cap (show 1/2≤c by linarith) h1,
    liminf_density_to_three_sevenths (show 0<1-c by linarith) (show 1-c≤3/7 by linarith)]
  unfold benchmark
  rw [if_neg (show ¬1≤1-c by linarith),if_pos (show 1-c≤1/2 by linarith),
    if_neg (show ¬1≤c by linarith),if_neg (show ¬c≤1/2 by linarith)]
  ring

end JSP000299
