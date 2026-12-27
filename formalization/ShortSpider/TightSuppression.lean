import ShortSpider.ChunkCertificate
import ShortSpider.LogPerturbation

namespace ShortSpider
open Polynomial

theorem upper_central_weak {P : Polynomial ℤ} {M m i : ℕ} (h : UpperRankBounds P M)
    (hMm : M  ≤  m) (hm : 120  ≤  m) (hi : 0   <   i) (hic : 8*m  ≤  25*i+25) :
    2*P.coeff i  ≤  9*P.coeff (i-1) := by
  have h₀ := h.2 (i-1)
  have hidx : i-1+1=i := by omega
  rw [hidx] at h₀
  have hcast : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
  rw [hcast] at h₀
  have hi' : (0:ℤ)   <   i := by omega
  have hmargin : 4*((M:ℤ)-(i:ℤ)+1)  ≤  9*(i:ℤ) := by omega
  have h₁ := mul_le_mul_of_nonneg_right hmargin (h.1 (i-1))
  have h₂ := mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℤ)  ≤  2)
  apply le_of_mul_le_mul_left _ hi'
  nlinarith only [h₁,h₂]


theorem low_one_suppression_tight {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M  ≤  m) (hm : 120  ≤  m) (hi : 0   <   i)
    (hic : 8*m  ≤  25*i+25) :
    (P.coeff i:ℝ)   ≤   (9/11:ℝ)*((P*low).coeff i:ℝ) := by
  have hh := upper_central_weak h hMm hm hi hic
  have hh' : 2*(P.coeff i:ℝ)  ≤  9*(P.coeff (i-1):ℝ) := by exact_mod_cast hh
  have hnon : 0  ≤  (P.coeff (i-1):ℝ) := by exact_mod_cast h.1 (i-1)
  have hc := coeff_mul_bit_succ P 1 (i-1)
  rw [show i-1+1=i by omega] at hc
  simp only [C_1,one_mul] at hc
  rw [low,hc]
  push_cast
  linarith only [hh',hnon]


theorem pair_one_suppression_tight {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M  ≤  m) (hm : 120  ≤  m) (hi : 2   ≤   i)
    (hic : 8*m  ≤  25*i) :
    ((P*paired).coeff i:ℝ)   ≤   (139/143:ℝ)*((P*fullPair).coeff i:ℝ) := by
  have h₁ := upper_central_weak h hMm hm (i:=i) (by omega) (by omega)
  have h₂ := upper_central_weak h hMm hm (i:=i-1) (by omega) (by omega)
  rw [show i-1-1=i-2 by omega] at h₂
  have h₁' : 2*(P.coeff i:ℝ)  ≤  9*(P.coeff (i-1):ℝ) := by exact_mod_cast h₁
  have h₂' : 2*(P.coeff (i-1):ℝ)  ≤  9*(P.coeff (i-2):ℝ) := by exact_mod_cast h₂
  have hnon : 0  ≤  (P.coeff (i-2):ℝ) := by exact_mod_cast h.1 (i-2)
  have he : i=(i-2)+1+1 := by omega
  have hpa : (P*paired).coeff i = P.coeff i + 3*P.coeff (i-1)+P.coeff (i-2) := by
    unfold paired
    rw [show (3:Polynomial ℤ)=C 3 by norm_num,show (X^2:Polynomial ℤ)=C 1*X^2 by simp,quadConv_coeff]
    conv_lhs => rw [he]
    simp [quadConv,shift,show (i-2)+1=i-1 by omega,← he,show i-1+1=i by omega]
  have hfu : (P*fullPair).coeff i = P.coeff i + 3*P.coeff (i-1)+2*P.coeff (i-2) := by
    rw [fullPair_eq,show (3:Polynomial ℤ)=C 3 by norm_num,show (2:Polynomial ℤ)=C 2 by norm_num,quadConv_coeff]
    conv_lhs => rw [he]
    simp [quadConv,shift,show (i-2)+1=i-1 by omega,← he,show i-1+1=i by omega]
  rw [hpa,hfu]
  push_cast
  linarith only [h₁',h₂',hnon]


theorem low_pow_suppression_tight {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 120  ≤  m) (hi : 0   <   i) (hic : 8*m  ≤  25*i+25)
    (n : ℕ) (hMm : M+n  ≤  m) :
    (P.coeff i:ℝ)   ≤   (9/11:ℝ)^n*((P*low^n).coeff i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := low_one_suppression_tight (upper_append_low h n) (by omega : M+n  ≤  m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (9/11:ℝ)^n by positivity)
    calc
      _   ≤   _ := h₁
      _   ≤   _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring


theorem pair_pow_suppression_tight {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 120  ≤  m) (hi : 2   ≤   i) (hic : 8*m  ≤  25*i)
    (n : ℕ) (hMm : M+2*n  ≤  m) :
    ((P*paired^n).coeff i:ℝ)   ≤   (139/143:ℝ)^n*((P*fullPair^n).coeff i:ℝ) := by
  induction n generalizing P M with
  | zero => simp
  | succ n ih =>
    have hP := upper_append_paired h 1
    have h₁ := ih (P:=P*paired^1) (M:=M+2*1) hP (by omega)
    have h₂ := pair_one_suppression_tight (upper_append_fullPair h n) (by omega : M+2*n  ≤  m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (139/143:ℝ)^n by positivity)
    simp only [pow_one] at h₁
    calc
      _ = ((P*paired*paired^n).coeff i:ℝ) := by rw [pow_succ]; ring_nf
      _   ≤   _ := h₁
      _ = (139/143:ℝ)^n*((P*fullPair^n*paired).coeff i:ℝ) := by rw [show P*paired*fullPair^n=P*fullPair^n*paired by ring]
      _   ≤   _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring

noncomputable def tightAmplitude (a c : ℕ) : ℝ := (9/11:ℝ)^a*(139/143:ℝ)^c

theorem tightAmplitude_nonneg (a c : ℕ) : 0  ≤  tightAmplitude a c := by unfold tightAmplitude; positivity

theorem switched_suppression_tight (a b c i : ℕ)
    (hm : 120  ≤  a+b+2*c) (hi : 8*(a+b+2*c)  ≤  25*i) :
    ((switched b c).coeff i:ℝ)   ≤  
      tightAmplitude a c*((reference a b c).coeff i:ℝ) := by
  let m := a+b+2*c
  have hb : UpperRankBounds (high^b) b := by
    simpa [high] using rankBounds_upper (rankBounds_pow_bit 2 (by norm_num) (by norm_num) b)
  have h₁ := pair_pow_suppression_tight hb (m:=m) (i:=i) hm (by omega) hi c (by omega)
  have h₂ := low_pow_suppression_tight (upper_append_fullPair hb c) (m:=m) (i:=i)
    hm (by omega) (by omega) a (by omega)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (139/143:ℝ)^c by positivity)
  have hpol : high^b*fullPair^c*low^a=reference a b c := by
    unfold reference fullPair
    rw [mul_pow,pow_add,pow_add]
    ring
  calc
    _   ≤   _ := h₁
    _   ≤   _ := h₃
    _ = _ := by rw [hpol,tightAmplitude]; ring

theorem successful_suppression_tight (a b c i : ℕ)
    (hm : 120  ≤  a+b+2*c) (hi : 8*(a+b+2*c)  ≤  25*i) :
    ((successful a b c).coeff i:ℝ)   ≤  
      tightAmplitude a c*((reference a b c).coeff i:ℝ) := by
  have h : (successful a b c).coeff i  ≤  (switched b c).coeff i := by
    unfold successful
    by_cases ha : a=0
    · simp only [ha,if_true,coeff_sub]
      linarith [correction_nonneg b c i]
    · simp [ha]
  exact (by exact_mod_cast h : ((successful a b c).coeff i:ℝ)  ≤  ((switched b c).coeff i:ℝ)).trans
    (switched_suppression_tight a b c i hm hi)

theorem correctionRatio_small_tight (b c i : ℕ) (hi : i ≤ b+2*c) :
    correctionRatio 0 b c i ≤ tightAmplitude 0 c := by
  have hp : 0 < ((reference 0 b c).coeff i:ℝ) := by exact_mod_cast reference_positive 0 b c i (by omega)
  have hh : (2:ℝ)^(b+c)*((correction b c).coeff i:ℝ) ≤ ((reference 0 b c).coeff i:ℝ) :=
    by exact_mod_cast correction_scaled_le_reference b c i
  have hE : 1 ≤ (2:ℝ)^(b+c)*tightAmplitude 0 c := by
    unfold tightAmplitude
    rw [pow_zero,one_mul,pow_add,mul_assoc,← mul_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hc : 0 ≤ ((correction b c).coeff i:ℝ) := by exact_mod_cast correction_nonneg b c i
  have h₁ := mul_le_mul_of_nonneg_right hE hc
  have h₂ := mul_le_mul_of_nonneg_left hh (tightAmplitude_nonneg 0 c)
  unfold correctionRatio
  apply (div_le_iff₀ hp).2
  nlinarith only [h₁,h₂]


theorem correctionRatio_slope_tight (b c i : ℕ) (hi : i+1  ≤  b+2*c)
    (hcentral : 25*(i+1)  ≤  17*(b+2*c)) :
    correctionRatio 0 b c (i+1)-correctionRatio 0 b c i  ≤  
      4*(c:ℝ)/((b:ℝ)+2*c)*tightAmplitude 0 c := by
  have hnon : 0  ≤  correctionRatio 0 b c i := by
    unfold correctionRatio
    exact div_nonneg (by exact_mod_cast correction_nonneg b c i)
      (by exact_mod_cast (reference_rankBounds 0 b c).1 i)
  by_cases he : b+c  ≤  i+1
  · have hm : (0:ℝ)  <  (b:ℝ)+2*c := by
      exact_mod_cast (show 0  <  b+2*c by omega)
    have hC : (b:ℝ)+2*c  ≤  4*(c:ℝ) := by
      exact_mod_cast (show b+2*c  ≤  4*c by omega)
    have hscale : 1  ≤  4*(c:ℝ)/((b:ℝ)+2*c) := (le_div_iff₀ hm).2 (by simpa using hC)
    have hmul := mul_le_mul_of_nonneg_right hscale (tightAmplitude_nonneg 0 c)
    have hsmall := correctionRatio_small_tight b c (i+1) hi
    linarith
  · have hz : (correction b c).coeff (i+1)=0 := by simp [correction_coeff,he]
    simp only [correctionRatio,hz,Int.cast_zero,zero_div,zero_sub]
    exact (neg_nonpos.mpr hnon).trans (by unfold tightAmplitude; positivity)


theorem successfulRatio_bounds_tight (a b c i : ℕ) (hi : i  ≤  a+b+2*c)
    (hm : 120  ≤  a+b+2*c) (hc : 8*(a+b+2*c)  ≤  25*i) :
    0  ≤  successfulRatio a b c i ∧ successfulRatio a b c i  ≤  tightAmplitude a c := by
  have hp : 0  <  ((reference a b c).coeff i:ℝ) := by exact_mod_cast reference_positive a b c i hi
  unfold successfulRatio
  exact ⟨div_nonneg (by exact_mod_cast (successful_bounded a b c i).1) hp.le,
    (div_le_iff₀ hp).2 (successful_suppression_tight a b c i hm hc)⟩


theorem successfulRatio_slope_tight (a b c i : ℕ)
    (hm : 120  ≤  a+b+2*c) (hlo : 8*(a+b+2*c)  ≤  25*i)
    (hhi : 25*(i+1)  ≤  17*(a+b+2*c)) :
    0  ≤  successfulRatio a b c i-successfulRatio a b c (i+1) ∧
      successfulRatio a b c i-successfulRatio a b c (i+1)  ≤  
        17*((a:ℝ)+c)/((a:ℝ)+b+2*c)*tightAmplitude a c := by
  have hdeg : i+1  ≤  a+b+2*c := by omega
  have hpos : 0  <  ((reference a b c).coeff i:ℝ) := by exact_mod_cast reference_positive a b c i (by omega)
  have hpos' : 0  <  ((reference a b c).coeff (i+1):ℝ) := by exact_mod_cast reference_positive a b c (i+1) hdeg
  have hM : 0  <  ((a:ℝ)+b+2*c) := by exact_mod_cast (show 0  <  a+b+2*c by omega)
  have hI : (i:ℝ)  ≤  17*((a:ℝ)+b+2*c)/25 := by
    have hhi' : 25*((i:ℝ)+1)  ≤  17*((a:ℝ)+b+2*c) := by exact_mod_cast hhi
    linarith
  have hMv : 0  <  ((a:ℝ)+b+2*c-i) := by linarith
  have hS := successful_lr_reference a b c i (i+1) (by omega)
  have hS' : ((successful a b c).coeff (i+1):ℝ)*((reference a b c).coeff i:ℝ)  ≤  
    ((successful a b c).coeff i:ℝ)*((reference a b c).coeff (i+1):ℝ) := by exact_mod_cast hS
  have hmono : successfulRatio a b c (i+1)  ≤  successfulRatio a b c i :=
    (div_le_div_iff₀ hpos' hpos).2 hS'
  refine ⟨sub_nonneg.mpr hmono,?_⟩
  have hQsmall : switchedRatio a b c i  ≤  tightAmplitude a c := by
    unfold switchedRatio
    exact (div_le_iff₀ hpos).2 (switched_suppression_tight a b c i hm hlo)
  have hQsmall' : 0  ≤  switchedRatio a b c i := by
    unfold switchedRatio
    exact div_nonneg (by exact_mod_cast switched_nonneg b c i) hpos.le
  have hQ := switchedRatio_slope a b c i (by omega)
  have hcoeff : 2*((a:ℝ)+2*c)/((a:ℝ)+b+2*c-i)   ≤  
      (13*((a:ℝ)+c))/((a:ℝ)+b+2*c) := by
    apply (div_le_div_iff₀ hMv hM).2
    have h₁ := mul_le_mul_of_nonneg_left (show (8/25:ℝ)*((a:ℝ)+b+2*c)  ≤  (a:ℝ)+b+2*c-i by linarith)
      (show 0  ≤  13*((a:ℝ)+c) by positivity)
    have h₂ := mul_nonneg (show 0  ≤  (a:ℝ) by positivity) hM.le
    have h₃ := mul_nonneg (show 0  ≤  (c:ℝ) by positivity) hM.le
    nlinarith only [h₁,h₂,h₃]
  have hQ' := (hQ.trans (mul_le_mul_of_nonneg_right hcoeff hQsmall')).trans
    (mul_le_mul_of_nonneg_left hQsmall (by positivity))
  by_cases ha : a=0
  · subst a
    have hC := correctionRatio_slope_tight b c i (by omega) (by omega)
    have hEq : ∀ j, successfulRatio 0 b c j=switchedRatio 0 b c j-correctionRatio 0 b c j := by
      intro j
      simp [successfulRatio,successful,switchedRatio,correctionRatio,sub_div]
    rw [hEq,hEq]
    push_cast at hQ' ⊢
    simp only [Nat.cast_zero,zero_add] at hQ' ⊢
    simp only [div_eq_mul_inv] at hQ' hC ⊢
    nlinarith only [hQ',hC]
  · have hEq : ∀ j, successfulRatio a b c j=switchedRatio a b c j := by
      intro j
      simp [successfulRatio,successful,switchedRatio,ha]
    rw [hEq,hEq]
    exact hQ'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [show 0  ≤  (a:ℝ)+c by positivity] : 13*((a:ℝ)+c)  ≤  17*((a:ℝ)+c)) hM.le)
      (tightAmplitude_nonneg a c))


theorem logCorrection_slope_tight (a b c i : ℕ) (hm : 120  ≤  a+b+2*c)
    (hi : 0  <  i) (hlo : 8*(a+b+2*c)  ≤  25*(i-1)) (hhi : 25*(i+1)  ≤  17*(a+b+2*c)) :
    |logCorrection a b c (i+1)-logCorrection a b c i|  ≤  
      (38*((a:ℝ)+c)+17)*tightAmplitude a c/((a:ℝ)+b+2*c) := by
  let m := a+b+2*c
  have hm' : 0  <  (m:ℝ) := by exact_mod_cast (show 0  <  m by omega)
  have hdt := invRank_curvature (a+c) (b+c) i hi (by omega) (by omega)
  have hdt' : |invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i|  ≤  17/(m:ℝ) := by
    have hpos : 0  ≤  invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i := by
      apply le_trans _ hdt.1
      positivity
    rw [abs_of_nonneg hpos]
    simpa [show a+c+(b+c)=m by omega] using hdt.2
  have hH := successfulRatio_slope_tight a b c (i-1) hm hlo (by omega)
  have hb₀ := successfulRatio_bounds_tight a b c (i-1) (by omega) hm hlo
  have hb₁ := successfulRatio_bounds_tight a b c i (by omega) hm (by omega)
  rw [show i-1+1=i by omega] at hH
  have hdH : |successfulRatio a b c i-successfulRatio a b c (i-1)|  ≤  
      17*((a:ℝ)+c)*tightAmplitude a c/(m:ℝ) := by
    rw [abs_sub_comm,abs_of_nonneg hH.1]
    simpa [m,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hH.2
  unfold logCorrection
  rw [show i+1-1=i by omega]
  have hh := Analytic.perturbation_wide (m:=(m:ℝ)) (s:=(a:ℝ)+c)
    (E:=tightAmplitude a c)
    hm' (by positivity) (tightAmplitude_nonneg a c)
    (invRank_nonneg _ _ _) (invRank_nonneg _ _ _)
    (invRank_central_upper _ _ _ (by omega) (by omega))
    hb₀.1 hb₁.1 hb₀.2 hdt' hdH
  simpa [m] using hh

end ShortSpider
