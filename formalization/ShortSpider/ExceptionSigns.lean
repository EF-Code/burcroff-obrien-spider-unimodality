import ShortSpider.Exceptions
namespace ShortSpider
open Polynomial
set_option maxHeartbeats 0
theorem exception_3_0_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 6 - normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 5) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((96:ℝ) * u^5 + (5488:ℝ) * u^4 + (124640:ℝ) * u^3 + (1405520:ℝ) * u^2 + (7868224:ℝ) * u + (17489472:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 6 - normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 5) * D = (96:ℝ) * u^5 + (5488:ℝ) * u^4 + (124640:ℝ) * u^3 + (1405520:ℝ) * u^2 + (7868224:ℝ) * u + (17489472:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_0_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 7 - normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 6) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((1536:ℝ) * u^6 + (108832:ℝ) * u^5 + (3204672:ℝ) * u^4 + (50199520:ℝ) * u^3 + (441211584:ℝ) * u^2 + (2063104768:ℝ) * u + (4009893888:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 7 - normPoly4 (3*u+30) (2*u+16) 1 4 3 1 0 6) * D = (1536:ℝ) * u^6 + (108832:ℝ) * u^5 + (3204672:ℝ) * u^4 + (50199520:ℝ) * u^3 + (441211584:ℝ) * u^2 + (2063104768:ℝ) * u + (4009893888:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_0_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 6 - normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 5) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((480:ℝ) * u^5 + (28384:ℝ) * u^4 + (668960:ℝ) * u^3 + (7855520:ℝ) * u^2 + (45967360:ℝ) * u + (107243136:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 6 - normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 5) * D = (480:ℝ) * u^5 + (28384:ℝ) * u^4 + (668960:ℝ) * u^3 + (7855520:ℝ) * u^2 + (45967360:ℝ) * u + (107243136:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_0_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 7 - normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 6) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((1920:ℝ) * u^6 + (136480:ℝ) * u^5 + (4032480:ℝ) * u^4 + (63392800:ℝ) * u^3 + (559262880:ℝ) * u^2 + (2625411520:ℝ) * u + (5123838720:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 7 - normPoly4 (3*u+30) (2*u+16) 1 5 7 2 0 6) * D = (1920:ℝ) * u^6 + (136480:ℝ) * u^5 + (4032480:ℝ) * u^4 + (63392800:ℝ) * u^3 + (559262880:ℝ) * u^2 + (2625411520:ℝ) * u + (5123838720:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_1_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 5 - normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 4) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((336:ℝ) * u^4 + (16008:ℝ) * u^3 + (284904:ℝ) * u^2 + (2245632:ℝ) * u + (6615840:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 5 - normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 4) * D = (336:ℝ) * u^4 + (16008:ℝ) * u^3 + (284904:ℝ) * u^2 + (2245632:ℝ) * u + (6615840:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_1_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 6 - normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 5) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((192:ℝ) * u^5 + (11760:ℝ) * u^4 + (287424:ℝ) * u^3 + (3503952:ℝ) * u^2 + (21306624:ℝ) * u + (51699648:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 6 - normPoly4 (3*u+31) (2*u+17) 1 4 3 1 0 5) * D = (192:ℝ) * u^5 + (11760:ℝ) * u^4 + (287424:ℝ) * u^3 + (3503952:ℝ) * u^2 + (21306624:ℝ) * u + (51699648:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_1_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 5 - normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 4) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((720:ℝ) * u^4 + (34320:ℝ) * u^3 + (611040:ℝ) * u^2 + (4817280:ℝ) * u + (14192640:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 5 - normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 4) * D = (720:ℝ) * u^4 + (34320:ℝ) * u^3 + (611040:ℝ) * u^2 + (4817280:ℝ) * u + (14192640:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_1_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 6 - normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 5) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((144:ℝ) * u^4 + (7008:ℝ) * u^3 + (127344:ℝ) * u^2 + (1024032:ℝ) * u + (3075072:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 6 - normPoly4 (3*u+31) (2*u+17) 1 5 7 2 0 5) * D = (144:ℝ) * u^4 + (7008:ℝ) * u^3 + (127344:ℝ) * u^2 + (1024032:ℝ) * u + (3075072:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_2_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 5 - normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 4) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((192:ℝ) * u^4 + (9240:ℝ) * u^3 + (166200:ℝ) * u^2 + (1324560:ℝ) * u + (3947328:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 5 - normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 4) * D = (192:ℝ) * u^4 + (9240:ℝ) * u^3 + (166200:ℝ) * u^2 + (1324560:ℝ) * u + (3947328:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_2_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 6 - normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 5) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((480:ℝ) * u^5 + (29424:ℝ) * u^4 + (720000:ℝ) * u^3 + (8791440:ℝ) * u^2 + (53567520:ℝ) * u + (130306176:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 6 - normPoly4 (3*u+32) (2*u+18) 1 4 3 1 0 5) * D = (480:ℝ) * u^5 + (29424:ℝ) * u^4 + (720000:ℝ) * u^3 + (8791440:ℝ) * u^2 + (53567520:ℝ) * u + (130306176:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_2_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 5 - normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 4) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((480:ℝ) * u^4 + (23256:ℝ) * u^3 + (421248:ℝ) * u^2 + (3381624:ℝ) * u + (10152912:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 5 - normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 4) * D = (480:ℝ) * u^4 + (23256:ℝ) * u^3 + (421248:ℝ) * u^2 + (3381624:ℝ) * u + (10152912:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_3_2_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 6 - normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 5) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((480:ℝ) * u^5 + (29472:ℝ) * u^4 + (722400:ℝ) * u^3 + (8836320:ℝ) * u^2 + (53939520:ℝ) * u + (131459328:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 6 - normPoly4 (3*u+32) (2*u+18) 1 5 7 2 0 5) * D = (480:ℝ) * u^5 + (29472:ℝ) * u^4 + (722400:ℝ) * u^3 + (8836320:ℝ) * u^2 + (53939520:ℝ) * u + (131459328:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_0_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 6 - normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 5) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((992:ℝ) * u^5 + (57312:ℝ) * u^4 + (1319840:ℝ) * u^3 + (15147360:ℝ) * u^2 + (86650688:ℝ) * u + (197691648:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 6 - normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 5) * D = (992:ℝ) * u^5 + (57312:ℝ) * u^4 + (1319840:ℝ) * u^3 + (15147360:ℝ) * u^2 + (86650688:ℝ) * u + (197691648:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_0_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 7 - normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 6) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((1280:ℝ) * u^6 + (91008:ℝ) * u^5 + (2689232:ℝ) * u^4 + (42274560:ℝ) * u^3 + (372880880:ℝ) * u^2 + (1749818112:ℝ) * u + (3413137728:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 7 - normPoly4 (3*u+30) (2*u+16) 1 5 6 4 1 6) * D = (1280:ℝ) * u^6 + (91008:ℝ) * u^5 + (2689232:ℝ) * u^4 + (42274560:ℝ) * u^3 + (372880880:ℝ) * u^2 + (1749818112:ℝ) * u + (3413137728:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_0_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 6 - normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 5) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((2016:ℝ) * u^5 + (116880:ℝ) * u^4 + (2701920:ℝ) * u^3 + (31137840:ℝ) * u^2 + (178924224:ℝ) * u + (410182080:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 6 - normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 5) * D = (2016:ℝ) * u^5 + (116880:ℝ) * u^4 + (2701920:ℝ) * u^3 + (31137840:ℝ) * u^2 + (178924224:ℝ) * u + (410182080:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_0_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 7 - normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 6) := by
  let D : ℝ := (2*u+17) * (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((1152:ℝ) * u^6 + (82464:ℝ) * u^5 + (2453664:ℝ) * u^4 + (38844000:ℝ) * u^3 + (345084768:ℝ) * u^2 + (1631208576:ℝ) * u + (3205378176:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 7 - normPoly4 (3*u+30) (2*u+16) 1 6 11 7 2 6) * D = (1152:ℝ) * u^6 + (82464:ℝ) * u^5 + (2453664:ℝ) * u^4 + (38844000:ℝ) * u^3 + (345084768:ℝ) * u^2 + (1631208576:ℝ) * u + (3205378176:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_1_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 6 - normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 5) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((448:ℝ) * u^5 + (26016:ℝ) * u^4 + (602248:ℝ) * u^3 + (6948024:ℝ) * u^2 + (39953824:ℝ) * u + (91623840:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 6 - normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 5) * D = (448:ℝ) * u^5 + (26016:ℝ) * u^4 + (602248:ℝ) * u^3 + (6948024:ℝ) * u^2 + (39953824:ℝ) * u + (91623840:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_1_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 7 - normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 6) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((2368:ℝ) * u^6 + (169728:ℝ) * u^5 + (5058304:ℝ) * u^4 + (80234880:ℝ) * u^3 + (714446272:ℝ) * u^2 + (3386239872:ℝ) * u + (6674443776:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 7 - normPoly4 (3*u+31) (2*u+17) 1 5 6 4 1 6) * D = (2368:ℝ) * u^6 + (169728:ℝ) * u^5 + (5058304:ℝ) * u^4 + (80234880:ℝ) * u^3 + (714446272:ℝ) * u^2 + (3386239872:ℝ) * u + (6674443776:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_1_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 6 - normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 5) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((1152:ℝ) * u^5 + (67728:ℝ) * u^4 + (1588560:ℝ) * u^3 + (18584160:ℝ) * u^2 + (108455808:ℝ) * u + (252628992:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 6 - normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 5) * D = (1152:ℝ) * u^5 + (67728:ℝ) * u^4 + (1588560:ℝ) * u^3 + (18584160:ℝ) * u^2 + (108455808:ℝ) * u + (252628992:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_1_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 7 - normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 6) := by
  let D : ℝ := (2*u+18) * (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((2880:ℝ) * u^6 + (207264:ℝ) * u^5 + (6203136:ℝ) * u^4 + (98828640:ℝ) * u^3 + (884057280:ℝ) * u^2 + (4210158336:ℝ) * u + (8339595264:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 7 - normPoly4 (3*u+31) (2*u+17) 1 6 11 7 2 6) * D = (2880:ℝ) * u^6 + (207264:ℝ) * u^5 + (6203136:ℝ) * u^4 + (98828640:ℝ) * u^3 + (884057280:ℝ) * u^2 + (4210158336:ℝ) * u + (8339595264:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_2_f_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 5 - normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 4) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((768:ℝ) * u^4 + (36096:ℝ) * u^3 + (635388:ℝ) * u^2 + (4964844:ℝ) * u + (14530824:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 5 - normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 4) * D = (768:ℝ) * u^4 + (36096:ℝ) * u^3 + (635388:ℝ) * u^2 + (4964844:ℝ) * u + (14530824:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_2_f_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 6 - normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 5) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((96:ℝ) * u^5 + (6336:ℝ) * u^4 + (165840:ℝ) * u^3 + (2153520:ℝ) * u^2 + (13883424:ℝ) * u + (35570304:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 6 - normPoly4 (3*u+32) (2*u+18) 1 5 6 4 1 5) * D = (96:ℝ) * u^5 + (6336:ℝ) * u^4 + (165840:ℝ) * u^3 + (2153520:ℝ) * u^2 + (13883424:ℝ) * u + (35570304:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_2_g_enter (u : ℝ) (hu : 0 ≤ u) :
    0 < (normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 6 - normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 5) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((288:ℝ) * u^5 + (16752:ℝ) * u^4 + (388320:ℝ) * u^3 + (4484400:ℝ) * u^2 + (25800672:ℝ) * u + (59165568:ℝ)) := by positivity
  have hEq : (normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 6 - normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 5) * D = (288:ℝ) * u^5 + (16752:ℝ) * u^4 + (388320:ℝ) * u^3 + (4484400:ℝ) * u^2 + (25800672:ℝ) * u + (59165568:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

theorem exception_4_2_g_leave (u : ℝ) (hu : 0 ≤ u) :
    0 < -(normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 7 - normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 6) := by
  let D : ℝ := (2*u+19) * (2*u+20) * (2*u+21) * (2*u+22) * (2*u+23) * (2*u+24) * (2*u+25)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpoly : 0 < ((4608:ℝ) * u^6 + (335712:ℝ) * u^5 + (10175520:ℝ) * u^4 + (164250720:ℝ) * u^3 + (1489216992:ℝ) * u^2 + (7191175488:ℝ) * u + (14448994560:ℝ)) := by positivity
  have hEq : -(normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 7 - normPoly4 (3*u+32) (2*u+18) 1 6 11 7 2 6) * D = (4608:ℝ) * u^6 + (335712:ℝ) * u^5 + (10175520:ℝ) * u^4 + (164250720:ℝ) * u^3 + (1489216992:ℝ) * u^2 + (7191175488:ℝ) * u + (14448994560:ℝ) := by
    dsimp [D]
    norm_num [normPoly4,ratioStep]
    field_simp <;> ring
  apply pos_of_mul_pos_left _ hD.le
  rw [hEq]
  exact hpoly

end ShortSpider
