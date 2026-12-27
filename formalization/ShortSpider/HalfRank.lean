import ShortSpider.MaskedChunkCertificate
import Mathlib.Algebra.Polynomial.Reverse

namespace ShortSpider
open Polynomial

noncomputable def symmetricProduct (b c : ℕ) : Polynomial ℤ := low^b*paired^c

theorem low_natDegree : low.natDegree=1 := by
  unfold low
  rw [add_comm,show (1:Polynomial ℤ)=C 1 by simp]
  exact natDegree_X_add_C 1

theorem paired_natDegree : paired.natDegree=2 := by
  unfold paired
  have hd : (X^2:Polynomial ℤ).natDegree=2 := by simp [natDegree_pow]
  have h3 : (3*X:Polynomial ℤ).natDegree=1 := by
    rw [show (3:Polynomial ℤ)=C 3 by norm_num]
    exact natDegree_C_mul_X 3 (by norm_num)
  have h := natDegree_add_le (1:Polynomial ℤ) (3*X)
  rw [natDegree_one,h3] at h
  calc
    _ = (X^2:Polynomial ℤ).natDegree := natDegree_add_eq_right_of_natDegree_lt (by rw [hd]; omega)
    _ = _ := hd

theorem low_ne_zero : low≠0 := by
  intro h
  have hh := congrArg (fun P : Polynomial ℤ => P.coeff 0) h
  simp [low] at hh

theorem paired_ne_zero : paired≠0 := by
  intro h
  have hh := congrArg (fun P : Polynomial ℤ => P.coeff 0) h
  simp [paired] at hh

theorem low_reverse : low.reverse=low := by
  ext k
  by_cases hk : k ≤ 1
  · rw [coeff_reverse,low_natDegree,revAt_le hk]
    interval_cases k <;> simp [low,coeff_one]
  · have hdeg : low.natDegree < k := by rw [low_natDegree]; omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le low) hdeg)]

theorem paired_reverse : paired.reverse=paired := by
  ext k
  by_cases hk : k ≤ 2
  · rw [coeff_reverse,paired_natDegree,revAt_le hk,paired_coeff,paired_coeff]
    interval_cases k <;> norm_num
  · have hdeg : paired.natDegree < k := by rw [paired_natDegree]; omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le paired) hdeg)]

theorem reverse_pow_of_domain' (P : Polynomial ℤ) (n : ℕ) :
    (P^n).reverse=P.reverse^n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    simpa only [C_1] using (reverse_C (1:ℤ))
  | succ n ih => rw [pow_succ,pow_succ,reverse_mul_of_domain,ih]

theorem symmetricProduct_reverse (b c : ℕ) : (symmetricProduct b c).reverse=symmetricProduct b c := by
  simp [symmetricProduct,reverse_mul_of_domain,reverse_pow_of_domain',low_reverse,paired_reverse]

theorem symmetricProduct_degree (b c : ℕ) : (symmetricProduct b c).natDegree=b+2*c := by
  unfold symmetricProduct
  rw [natDegree_mul (pow_ne_zero _ low_ne_zero) (pow_ne_zero _ paired_ne_zero),natDegree_pow,natDegree_pow,low_natDegree,paired_natDegree]
  omega

theorem symmetricProduct_symm (b c i : ℕ) (hi : i ≤ b+2*c) :
    (symmetricProduct b c).coeff i=(symmetricProduct b c).coeff (b+2*c-i) := by
  conv_lhs => rw [← symmetricProduct_reverse b c,coeff_reverse,symmetricProduct_degree,revAt_le hi]

theorem symmetricProduct_noHoles (b c : ℕ) : NoHoles (symmetricProduct b c).coeff := by
  have h := noHoles_mul_pow_bit (noHoles_paired_pow c) (v:=1) (by norm_num) b
  simpa [symmetricProduct,low,mul_comm] using h

theorem symmetricProduct_lr_shift (b c : ℕ) :
    LR (symmetricProduct b c).coeff (shift (symmetricProduct b c).coeff) := by
  have h := lc_mul_pow_bit lr_one_shift (w:=1) (by norm_num) b
  have h' := lc_mul_pow_quad h (v:=3) (w:=1) (by norm_num) (by norm_num) (by norm_num) c
  simpa [symmetricProduct,low,paired] using h'

theorem symmetricProduct_prefix (b c k : ℕ) (hk : 2*(k+1) ≤ b+2*c) :
    (symmetricProduct b c).coeff k ≤ (symmetricProduct b c).coeff (k+1) := by
  have h := symmetricProduct_lr_shift b c (k+1) (b+2*c-k) (by omega)
  rw [shift,show shift (symmetricProduct b c).coeff (b+2*c-k)=
    (symmetricProduct b c).coeff (b+2*c-k-1) by
      have he : b+2*c-k=(b+2*c-k-1)+1 := by omega
      conv_lhs => rw [he]
      rfl] at h
  rw [← symmetricProduct_symm b c k (by omega),show b+2*c-k-1=b+2*c-(k+1) by omega,
    ← symmetricProduct_symm b c (k+1) (by omega)] at h
  have hpos := (symmetricProduct_noHoles b c).1 k
  have hpos' := (symmetricProduct_noHoles b c).1 (k+1)
  by_contra hn
  have hlt : (symmetricProduct b c).coeff (k+1) < (symmetricProduct b c).coeff k := lt_of_not_ge hn
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (symmetricProduct b c).coeff k+(symmetricProduct b c).coeff (k+1) by omega)]

theorem lr_low_high : LR low.coeff high.coeff := by
  intro i j hij
  simp [low,high,coeff_add,coeff_one,coeff_X,coeff_C_mul]
  split_ifs <;> norm_num at * <;> omega

theorem lr_low_high_pow (b : ℕ) : LR (low^b).coeff (high^b).coeff := by
  induction b with
  | zero => intro i j hij; simp [mul_comm]
  | succ b ih =>
    have h₁ : LR (low^b*low).coeff (high^b*low).coeff := by
      simpa [low,pow_one] using lr_mul_pow_bit ih (w:=1) (by norm_num) 1
    have h₂ : LR (high^b*low).coeff (high^b*high).coeff := by
      simpa [high,mul_comm] using lr_mul_pow_bit lr_low_high (w:=2) (by norm_num) b
    have h₃ : NoHoles (high^b*low).coeff := by
      have hh := noHoles_mul_pow_bit (noHoles_mul_pow_bit noHoles_one (v:=2) (by norm_num) b)
        (v:=1) (by norm_num) 1
      simpa [low,high] using hh
    have hf := noHoles_mul_pow_bit noHoles_one (v:=1) (by norm_num) (b+1)
    have hg := noHoles_mul_pow_bit noHoles_one (v:=2) (by norm_num) (b+1)
    simpa [pow_succ] using lr_trans_noHoles h₁ h₂ h₃
      (by simpa [low,pow_succ] using hf.1) (by simpa [high,pow_succ] using hg.1)

theorem symmetricProduct_lr_switched (b c : ℕ) :
    LR (symmetricProduct b c).coeff (switched b c).coeff := by
  have h := lr_mul_pow_quad (lr_low_high_pow b) (v:=3) (w:=1) (by norm_num) (by norm_num) (by norm_num) c
  simpa [symmetricProduct,switched,paired] using h

theorem symmetricProduct_positive (b c i : ℕ) (hi : i ≤ b+2*c) :
    0 < (symmetricProduct b c).coeff i := by
  have h : CoeffLE (low^2) paired := by
    intro k
    rw [paired_coeff,show low^2=1+2*X+X^2 by unfold low; ring]
    simp [coeff_add,coeff_one,coeff_X,coeff_X_pow,coeff_C_mul]
    repeat' split <;> norm_num at * <;> omega
  have hh := coeffLE_mul (show CoeffLE (low^b) (low^b) from fun _=>le_rfl)
    (coeffLE_pow h (coeffNonneg_pow low_nonneg 2) c)
    (coeffNonneg_pow low_nonneg b) (coeffNonneg_pow (coeffNonneg_pow low_nonneg 2) c) i
  rw [show low^b*(low^2)^c=low^(b+2*c) by rw [← pow_mul,← pow_add]] at hh
  have hpos : 0 < (low^(b+2*c)).coeff i := by
    simpa [low] using weighted_product_positive 0 (b+2*c) i (by omega)
  exact hpos.trans_le hh

theorem switched_half_prefix (b c k : ℕ) (hk : 2*(k+1) ≤ b+2*c) :
    (switched b c).coeff k ≤ (switched b c).coeff (k+1) := by
  have h₁ := symmetricProduct_prefix b c k hk
  have h₂ := symmetricProduct_lr_switched b c k (k+1) (by omega)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (switched_nonneg b c k)
  have hh := h₃.trans h₂
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using hh) (symmetricProduct_positive b c k (by omega))

theorem actual_half_prefix (a b c i : ℕ) (ha : a ≤ 2) (hi : 2*(i+1) ≤ a+b+2*c) :
    (omissionPoly a b c).coeff i < (omissionPoly a b c).coeff (i+1) := by
  have hP := (reference_rankBounds a b c).2 i
  have hp := reference_positive a b c i (by omega)
  have hstrict : (reference a b c).coeff i < (reference a b c).coeff (i+1) := by
    have hmargin : ((i:ℤ)+1) < ((a+b+2*c:ℕ):ℤ)-(i:ℤ) := by omega
    have hh := mul_lt_mul_of_pos_right hmargin hp
    exact lt_of_mul_lt_mul_left (hh.trans_le hP.1) (by omega : 0 ≤ (i:ℤ)+1)
  cases i with
  | zero =>
    rw [omission_coeff_zero,omission_coeff_succ]
    linarith [(successful_bounded a b c 0).1]
  | succ i =>
    rw [omission_coeff_succ,omission_coeff_succ]
    have hQ := switched_half_prefix b c i (by omega)
    have hS : (successful a b c).coeff i ≤ (successful a b c).coeff (i+1) := by
      unfold successful
      by_cases hac : a=0
      · subst a
        have hc₀ : (correction b c).coeff i=0 := by rw [correction_coeff,if_neg (by omega)]
        have hc₁ : (correction b c).coeff (i+1)=0 := by rw [correction_coeff,if_neg (by omega)]
        simp [hc₀,hc₁,hQ]
      · simp [hac,hQ]
    exact add_lt_add_of_lt_of_le hstrict hS

theorem actual_firstMode_half (a b c p : ℕ) (ha : a ≤ 2)
    (hp : FirstMode (omissionPoly a b c).coeff p) :
    (a+b+2*c)/2 ≤ p := by
  by_contra hn
  exact (not_lt_of_ge (hp.1 (p+1))) (actual_half_prefix a b c p ha (by omega))

end ShortSpider
