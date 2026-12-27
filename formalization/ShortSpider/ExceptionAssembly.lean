import ShortSpider.ExceptionSigns
import ShortSpider.ExceptionSmall

namespace ShortSpider
open Polynomial

theorem mode_eq_of_strict_neighbors {f : ℕ→ℤ} {p k : ℕ}
    (hp : HasMode f p) (hk : 0  <  k) (hlo : f (k-1)  <  f k) (hhi : f (k+1)  <  f k) : p=k := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := hp.2 (k-1) (by omega)
    rw [show k-1+1=k by omega] at hh
    exact (not_lt_of_ge hh) hlo
  · exact (not_lt_of_ge (hp.1 k h)) hhi

theorem normalized_mode_eq {P : Polynomial ℤ} (b n j p : ℕ)
    (u₀ u₁ u₂ u₃ u₄ : ℤ)
    (hP : P=high^b*poly4 u₀ u₁ u₂ u₃ u₄) (hn : n  ≤  b) (hj : 5  ≤  j)
    (hp : HasMode P.coeff p)
    (hlo : normPoly4 b n u₀ u₁ u₂ u₃ u₄ (j-1)  <  normPoly4 b n u₀ u₁ u₂ u₃ u₄ j)
    (hhi : normPoly4 b n u₀ u₁ u₂ u₃ u₄ (j+1)  <  normPoly4 b n u₀ u₁ u₂ u₃ u₄ j) :
    p=n+j := by
  have hpos : 0  <  highCoeff b n := by
    have h : 0  <  (high^b).coeff n := by
      simpa [high,low,weighted] using weighted_positive 0 b n (by omega)
    unfold highCoeff
    exact_mod_cast h
  have h₀ := normalized_poly4 b n (j-1) u₀ u₁ u₂ u₃ u₄ (by omega)
  have h₁ := normalized_poly4 b n j u₀ u₁ u₂ u₃ u₄ (by omega)
  have h₂ := normalized_poly4 b n (j+1) u₀ u₁ u₂ u₃ u₄ (by omega)
  rw [← hP,show n+(j-1)=n+j-1 by omega] at h₀
  rw [← hP] at h₁
  rw [← hP,show n+(j+1)=n+j+1 by omega] at h₂
  apply mode_eq_of_strict_neighbors hp (by omega)
  · have hh := mul_lt_mul_of_pos_left hlo hpos
    rw [← h₀,← h₁] at hh
    exact_mod_cast hh
  · have hh := mul_lt_mul_of_pos_left hhi hpos
    rw [← h₂,← h₁] at hh
    exact_mod_cast hh

theorem exception_3_0_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+30) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_3_0_f_enter (u:ℝ) (by positivity)
  have hhi := exception_3_0_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+30) 0) (3*u+30) (2*u+16) 6 p
    1 4 3 1 0 (exception_f3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_3_0_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 2 (3*u+30+1) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_3_0_g_enter (u:ℝ) (by positivity)
  have hhi := exception_3_0_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 2 (3*u+30+1) 0) (3*u+30) (2*u+16) 6 p
    1 5 7 2 0 (exception_g3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_3_1_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+31) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_3_1_f_enter (u:ℝ) (by positivity)
  have hhi := exception_3_1_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+31) 0) (3*u+31) (2*u+17) 5 p
    1 4 3 1 0 (exception_f3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_3_1_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 2 (3*u+31+1) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_3_1_g_enter (u:ℝ) (by positivity)
  have hhi := exception_3_1_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 2 (3*u+31+1) 0) (3*u+31) (2*u+17) 5 p
    1 5 7 2 0 (exception_g3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_3_2_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+32) 0).coeff p) : p=2*u+23 := by
  have hlo := exception_3_2_f_enter (u:ℝ) (by positivity)
  have hhi := exception_3_2_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+32) 0) (3*u+32) (2*u+18) 5 p
    1 4 3 1 0 (exception_f3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_3_2_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 2 (3*u+32+1) 0).coeff p) : p=2*u+23 := by
  have hlo := exception_3_2_g_enter (u:ℝ) (by positivity)
  have hhi := exception_3_2_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 2 (3*u+32+1) 0) (3*u+32) (2*u+18) 5 p
    1 5 7 2 0 (exception_g3 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_0_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 4 (3*u+30) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_4_0_f_enter (u:ℝ) (by positivity)
  have hhi := exception_4_0_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 4 (3*u+30) 0) (3*u+30) (2*u+16) 6 p
    1 5 6 4 1 (exception_f4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_0_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+30+1) 0).coeff p) : p=2*u+22 := by
  have hlo := exception_4_0_g_enter (u:ℝ) (by positivity)
  have hhi := exception_4_0_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+30+1) 0) (3*u+30) (2*u+16) 6 p
    1 6 11 7 2 (exception_g4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_1_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 4 (3*u+31) 0).coeff p) : p=2*u+23 := by
  have hlo := exception_4_1_f_enter (u:ℝ) (by positivity)
  have hhi := exception_4_1_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 4 (3*u+31) 0) (3*u+31) (2*u+17) 6 p
    1 5 6 4 1 (exception_f4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_1_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+31+1) 0).coeff p) : p=2*u+23 := by
  have hlo := exception_4_1_g_enter (u:ℝ) (by positivity)
  have hhi := exception_4_1_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+31+1) 0) (3*u+31) (2*u+17) 6 p
    1 6 11 7 2 (exception_g4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_2_f_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 4 (3*u+32) 0).coeff p) : p=2*u+23 := by
  have hlo := exception_4_2_f_enter (u:ℝ) (by positivity)
  have hhi := exception_4_2_f_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 4 (3*u+32) 0) (3*u+32) (2*u+18) 5 p
    1 5 6 4 1 (exception_f4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega

theorem exception_4_2_g_mode (u p : ℕ)
    (hp : HasMode (omissionPoly 3 (3*u+32+1) 0).coeff p) : p=2*u+24 := by
  have hlo := exception_4_2_g_enter (u:ℝ) (by positivity)
  have hhi := exception_4_2_g_leave (u:ℝ) (by positivity)
  have he := normalized_mode_eq (P:=omissionPoly 3 (3*u+32+1) 0) (3*u+32) (2*u+18) 6 p
    1 6 11 7 2 (exception_g4 _) (by omega) (by omega) hp
    (by push_cast; linarith only [hlo]) (by push_cast; linarith only [hhi])
  omega
theorem exception_step (hbridge : Exact.bridgeFast 540=true)
    (a b p q : ℕ) (ha : a=3 ∨ a=4)
    (hp : FirstMode (omissionPoly a b 0).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) 0).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hb : b < 30
  · exact correctedFast_step a b 0 (a-1) (b+1) 0 p q (exceptionSmall_pair a b ha hb) hp hq
  · obtain ⟨p',hp'⟩ := actual_hasMode_of_bridge hbridge a b 0
    obtain ⟨q',hq'⟩ := actual_hasMode_of_bridge hbridge (a-1) (b+1) 0
    have hpm := firstMode_hasMode hp' hp
    have hqm := firstMode_hasMode hq' hq
    let u := (b-30)/3
    let r := (b-30)%3
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have hb' : b=3*u+30+r := by dsimp [u,r]; omega
    have hr' : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases ha with rfl | rfl
    · rcases hr' with hr | hr | hr
      · have he : b=3*u+30 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_0_f_mode u p hpm
        have h₂ := exception_3_0_g_mode u q hqm
        omega
      · have he : b=3*u+31 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_1_f_mode u p hpm
        have h₂ := exception_3_1_g_mode u q hqm
        omega
      · have he : b=3*u+32 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_2_f_mode u p hpm
        have h₂ := exception_3_2_g_mode u q hqm
        omega
    · rcases hr' with hr | hr | hr
      · have he : b=3*u+30 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_0_f_mode u p hpm
        have h₂ := exception_4_0_g_mode u q hqm
        omega
      · have he : b=3*u+31 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_1_f_mode u p hpm
        have h₂ := exception_4_1_g_mode u q hqm
        omega
      · have he : b=3*u+32 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_2_f_mode u p hpm
        have h₂ := exception_4_2_g_mode u q hqm
        omega

end ShortSpider
