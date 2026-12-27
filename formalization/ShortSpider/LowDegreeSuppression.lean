import ShortSpider.GeneralWideHalfMask

namespace ShortSpider
open Polynomial

theorem upper_central_half_lowDegree {P : Polynomial ℤ} {M m i : ℕ} (h : UpperRankBounds P M)
    (hMm : M  ≤  m) (hm : 60  ≤  m) (hi : 0   <   i) (hic : 9*m  ≤  20*i+20) :
    1*P.coeff i  ≤  3*P.coeff (i-1) := by
  have h₀ := h.2 (i-1)
  have hidx : i-1+1=i := by omega
  rw [hidx] at h₀
  have hcast : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
  rw [hcast] at h₀
  have hi' : (0:ℤ)   <   i := by omega
  have hmargin : 2*((M:ℤ)-(i:ℤ)+1)  ≤  3*(i:ℤ) := by omega
  have h₁ := mul_le_mul_of_nonneg_right hmargin (h.1 (i-1))
  have h₂ := mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℤ)  ≤  1)
  apply le_of_mul_le_mul_left _ hi'
  nlinarith only [h₁,h₂]


theorem low_one_suppression_half_lowDegree {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M  ≤  m) (hm : 60  ≤  m) (hi : 0   <   i)
    (hic : 9*m  ≤  20*i+20) :
    (P.coeff i:ℝ)   ≤   (3/4:ℝ)*((P*low).coeff i:ℝ) := by
  have hh := upper_central_half_lowDegree h hMm hm hi hic
  have hh' : 1*(P.coeff i:ℝ)  ≤  3*(P.coeff (i-1):ℝ) := by exact_mod_cast hh
  have hnon : 0  ≤  (P.coeff (i-1):ℝ) := by exact_mod_cast h.1 (i-1)
  have hc := coeff_mul_bit_succ P 1 (i-1)
  rw [show i-1+1=i by omega] at hc
  simp only [C_1,one_mul] at hc
  rw [low,hc]
  push_cast
  linarith only [hh',hnon]


theorem pair_one_suppression_half_lowDegree {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M  ≤  m) (hm : 60  ≤  m) (hi : 2   ≤   i)
    (hic : 9*m  ≤  20*i) :
    ((P*paired).coeff i:ℝ)   ≤   (19/20:ℝ)*((P*fullPair).coeff i:ℝ) := by
  have h₁ := upper_central_half_lowDegree h hMm hm (i:=i) (by omega) (by omega)
  have h₂ := upper_central_half_lowDegree h hMm hm (i:=i-1) (by omega) (by omega)
  rw [show i-1-1=i-2 by omega] at h₂
  have h₁' : 1*(P.coeff i:ℝ)  ≤  3*(P.coeff (i-1):ℝ) := by exact_mod_cast h₁
  have h₂' : 1*(P.coeff (i-1):ℝ)  ≤  3*(P.coeff (i-2):ℝ) := by exact_mod_cast h₂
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


theorem low_pow_suppression_half_lowDegree {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 60  ≤  m) (hi : 0   <   i) (hic : 9*m  ≤  20*i+20)
    (n : ℕ) (hMm : M+n  ≤  m) :
    (P.coeff i:ℝ)   ≤   (3/4:ℝ)^n*((P*low^n).coeff i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := low_one_suppression_half_lowDegree (upper_append_low h n) (by omega : M+n  ≤  m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (3/4:ℝ)^n by positivity)
    calc
      _   ≤   _ := h₁
      _   ≤   _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring


theorem pair_pow_suppression_half_lowDegree {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 60  ≤  m) (hi : 2   ≤   i) (hic : 9*m  ≤  20*i)
    (n : ℕ) (hMm : M+2*n  ≤  m) :
    ((P*paired^n).coeff i:ℝ)   ≤   (19/20:ℝ)^n*((P*fullPair^n).coeff i:ℝ) := by
  induction n generalizing P M with
  | zero => simp
  | succ n ih =>
    have hP := upper_append_paired h 1
    have h₁ := ih (P:=P*paired^1) (M:=M+2*1) hP (by omega)
    have h₂ := pair_one_suppression_half_lowDegree (upper_append_fullPair h n) (by omega : M+2*n  ≤  m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (19/20:ℝ)^n by positivity)
    simp only [pow_one] at h₁
    calc
      _ = ((P*paired*paired^n).coeff i:ℝ) := by rw [pow_succ]; ring_nf
      _   ≤   _ := h₁
      _ = (19/20:ℝ)^n*((P*fullPair^n*paired).coeff i:ℝ) := by rw [show P*paired*fullPair^n=P*fullPair^n*paired by ring]
      _   ≤   _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring

noncomputable def halfAmplitude_lowDegree (a c : ℕ) : ℝ := (3/4:ℝ)^a*(19/20:ℝ)^c

theorem halfAmplitude_nonneg_lowDegree (a c : ℕ) : 0  ≤  halfAmplitude_lowDegree a c := by unfold halfAmplitude_lowDegree; positivity

theorem switched_suppression_half_lowDegree (a b c i : ℕ)
    (hm : 60  ≤  a+b+2*c) (hi : 9*(a+b+2*c)  ≤  20*i) :
    ((switched b c).coeff i:ℝ)   ≤  
      halfAmplitude_lowDegree a c*((reference a b c).coeff i:ℝ) := by
  let m := a+b+2*c
  have hb : UpperRankBounds (high^b) b := by
    simpa [high] using rankBounds_upper (rankBounds_pow_bit 2 (by norm_num) (by norm_num) b)
  have h₁ := pair_pow_suppression_half_lowDegree hb (m:=m) (i:=i) hm (by omega) hi c (by omega)
  have h₂ := low_pow_suppression_half_lowDegree (upper_append_fullPair hb c) (m:=m) (i:=i)
    hm (by omega) (by omega) a (by omega)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0  ≤  (19/20:ℝ)^c by positivity)
  have hpol : high^b*fullPair^c*low^a=reference a b c := by
    unfold reference fullPair
    rw [mul_pow,pow_add,pow_add]
    ring
  calc
    _   ≤   _ := h₁
    _   ≤   _ := h₃
    _ = _ := by rw [hpol,halfAmplitude_lowDegree]; ring

theorem successful_suppression_half_lowDegree (a b c i : ℕ)
    (hm : 60  ≤  a+b+2*c) (hi : 9*(a+b+2*c)  ≤  20*i) :
    ((successful a b c).coeff i:ℝ)   ≤  
      halfAmplitude_lowDegree a c*((reference a b c).coeff i:ℝ) := by
  have h : (successful a b c).coeff i  ≤  (switched b c).coeff i := by
    unfold successful
    by_cases ha : a=0
    · simp only [ha,if_true,coeff_sub]
      linarith [correction_nonneg b c i]
    · simp [ha]
  exact (by exact_mod_cast h : ((successful a b c).coeff i:ℝ)  ≤  ((switched b c).coeff i:ℝ)).trans
    (switched_suppression_half_lowDegree a b c i hm hi)

theorem correctionRatio_small_half_lowDegree (b c i : ℕ) (hi : i ≤ b+2*c) :
    correctionRatio 0 b c i ≤ halfAmplitude_lowDegree 0 c := by
  have hp : 0 < ((reference 0 b c).coeff i:ℝ) := by exact_mod_cast reference_positive 0 b c i (by omega)
  have hh : (2:ℝ)^(b+c)*((correction b c).coeff i:ℝ) ≤ ((reference 0 b c).coeff i:ℝ) :=
    by exact_mod_cast correction_scaled_le_reference b c i
  have hE : 1 ≤ (2:ℝ)^(b+c)*halfAmplitude_lowDegree 0 c := by
    unfold halfAmplitude_lowDegree
    rw [pow_zero,one_mul,pow_add,mul_assoc,← mul_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hc : 0 ≤ ((correction b c).coeff i:ℝ) := by exact_mod_cast correction_nonneg b c i
  have h₁ := mul_le_mul_of_nonneg_right hE hc
  have h₂ := mul_le_mul_of_nonneg_left hh (halfAmplitude_nonneg_lowDegree 0 c)
  unfold correctionRatio
  apply (div_le_iff₀ hp).2
  nlinarith only [h₁,h₂]


theorem successfulRatio_bounds_half_lowDegree (a b c i : ℕ) (hi : i  ≤  a+b+2*c)
    (hm : 60  ≤  a+b+2*c) (hc : 9*(a+b+2*c)  ≤  20*i) :
    0  ≤  successfulRatio a b c i ∧ successfulRatio a b c i  ≤  halfAmplitude_lowDegree a c := by
  have hp : 0  <  ((reference a b c).coeff i:ℝ) := by exact_mod_cast reference_positive a b c i hi
  unfold successfulRatio
  exact ⟨div_nonneg (by exact_mod_cast (successful_bounded a b c i).1) hp.le,
    (div_le_iff₀ hp).2 (successful_suppression_half_lowDegree a b c i hm hc)⟩



end ShortSpider
