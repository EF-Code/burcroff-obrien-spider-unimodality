import ShortSpider.Formula

namespace ShortSpider

open Polynomial

/-- Weighted addition bounds without division. The proof works directly by
multiplying by a weight-one or weight-two bit and does not assume a coupling. -/
def RankBounds (P : Polynomial ℤ) (m : ℕ) : Prop :=
  (∀ i, 0≤P.coeff i) ∧
    ∀ i : ℕ, ((m:ℤ)-(i:ℤ))*P.coeff i ≤ ((i:ℤ)+1)*P.coeff (i+1) ∧
      ((i:ℤ)+1)*P.coeff (i+1) ≤ 2*((m:ℤ)-(i:ℤ))*P.coeff i

theorem rankBounds_one : RankBounds 1 0 := by
  constructor
  · intro i
    simp [coeff_one]; split <;> norm_num
  · intro i
    cases i <;> simp [coeff_one]

theorem coeff_mul_bit_zero (P : Polynomial ℤ) (w : ℤ) :
    (P*(1+C w*X)).coeff 0=P.coeff 0 := by simp [mul_add]

theorem coeff_mul_bit_succ (P : Polynomial ℤ) (w : ℤ) (i : ℕ) :
    (P*(1+C w*X)).coeff (i+1)=P.coeff (i+1)+w*P.coeff i := by
  have h : P*(1+C w*X)=P+C w*(P*X) := by ring
  rw [h,coeff_add,coeff_C_mul,coeff_mul_X]

theorem rankBounds_mul_bit {P : Polynomial ℤ} {m : ℕ} (h : RankBounds P m)
    (w : ℤ) (hw1 : 1≤w) (hw2 : w≤2) :
    RankBounds (P*(1+C w*X)) (m+1) := by
  have hw0 : 0≤w := by omega
  constructor
  · intro i
    cases i with
    | zero => rw [coeff_mul_bit_zero]; exact h.1 _
    | succ i =>
      rw [coeff_mul_bit_succ]
      exact add_nonneg (h.1 _) (mul_nonneg hw0 (h.1 _))
  · intro i
    cases i with
    | zero =>
      simp only [coeff_mul_bit_zero,coeff_mul_bit_succ,Nat.cast_zero,Nat.cast_succ,
        sub_zero,zero_add,one_mul]
      have h0 := h.2 0
      norm_num at h0
      have h₁ := mul_le_mul_of_nonneg_right hw1 (h.1 0)
      have h₂ := mul_le_mul_of_nonneg_right hw2 (h.1 0)
      constructor <;> nlinarith [h0.1,h0.2]
    | succ i =>
      simp only [coeff_mul_bit_succ,Nat.cast_succ]
      obtain ⟨hl,hu⟩ := h.2 (i+1)
      obtain ⟨h'l,h'u⟩ := h.2 i
      push_cast at hl hu
      have h₁ := mul_le_mul_of_nonneg_left h'l hw0
      have h₂ := mul_le_mul_of_nonneg_left h'u hw0
      have h₃ := mul_le_mul_of_nonneg_right hw1 (h.1 (i+1))
      have h₄ := mul_le_mul_of_nonneg_right hw2 (h.1 (i+1))
      constructor <;> nlinarith

theorem rankBounds_pow_bit (w : ℤ) (hw1 : 1≤w) (hw2 : w≤2) (n : ℕ) :
    RankBounds ((1+C w*X)^n) n := by
  induction n with
  | zero => simpa using rankBounds_one
  | succ n ih =>
    rw [pow_succ]
    exact rankBounds_mul_bit ih w hw1 hw2

theorem rankBounds_append_bits {P : Polynomial ℤ} {m : ℕ}
    (h : RankBounds P m) (w : ℤ) (hw1 : 1≤w) (hw2 : w≤2) (n : ℕ) :
    RankBounds (P*(1+C w*X)^n) (m+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact rankBounds_mul_bit ih w hw1 hw2

theorem weighted_product_rankBounds (p q : ℕ) :
    RankBounds ((1+X)^q*(1+2*X)^p) (q+p) := by
  simpa using rankBounds_append_bits
    (rankBounds_pow_bit 1 (by norm_num) (by norm_num) q) 2 (by norm_num) (by norm_num) p

theorem rankBounds_pos {P : Polynomial ℤ} {m : ℕ} (h : RankBounds P m)
    (h0 : 0<P.coeff 0) (i : ℕ) (hi : i≤m) :
    0<P.coeff i := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hip := ih (by omega)
    have hm : 0 < (m:ℤ)-(i:ℤ) := by omega
    have hmul := mul_pos hm hip
    have ht := h.2 i
    by_contra hneg
    have hn : P.coeff (i+1)≤0 := by omega
    have hn' := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤(i:ℤ)+1 by positivity) hn
    linarith [ht.1]

theorem weighted_product_positive (p q i : ℕ) (hi : i≤q+p) :
    0<((1+X)^q*(1+2*X)^p : Polynomial ℤ).coeff i := by
  apply rankBounds_pos (weighted_product_rankBounds p q) _ i hi
  simp [Polynomial.coeff_zero_eq_eval_zero]


theorem rankBounds_zero_above {P : Polynomial ℤ} {m : ℕ}
    (h : RankBounds P m) {i : ℕ} (hi : m < i) : P.coeff i=0 := by
  by_contra he
  have hp : 0<P.coeff i := lt_of_le_of_ne (h.1 i) (Ne.symm he)
  have hm : (m:ℤ)-(i:ℤ)<0 := by omega
  have hneg := mul_neg_of_neg_of_pos hm hp
  have hnon := mul_nonneg (show (0:ℤ)≤(i:ℤ)+1 by positivity) (h.1 (i+1))
  linarith [(h.2 i).2]

/-- Up to floor(m/3) the weighted product strictly dominates the
maximum possible increase contributed by the switched arm term. -/
theorem strict_prefix_from_rankBounds {P : Polynomial ℤ} {m : ℕ}
    (h : RankBounds P m) (h0 : 0<P.coeff 0) (S F : ℕ→ℤ)
    (hS : ∀ k, 0≤S k ∧ S k≤P.coeff k)
    (hF0 : F 0=P.coeff 0)
    (hF : ∀ k, F (k+1)=P.coeff (k+1)+S k)
    (k : ℕ) (hk : 3*(k+1)≤m) : F k<F (k+1) := by
  have hp := rankBounds_pos h h0 k (by omega)
  have hl := (h.2 k).1
  have hmargin : 2*((k:ℤ)+1)<(m:ℤ)-(k:ℤ) := by omega
  have hmul := mul_lt_mul_of_pos_right hmargin hp
  have h2 : 2*P.coeff k<P.coeff (k+1) := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (show (0:ℤ)≤(k:ℤ)+1 by positivity)
    nlinarith
  cases k with
  | zero =>
    rw [hF0,hF]
    linarith [(hS 0).1]
  | succ k =>
    rw [hF,hF]
    have hprev := (h.2 k).1
    have hpp := h.1 k
    have hmargin' : (k:ℤ)+1≤(m:ℤ)-(k:ℤ) := by omega
    have hmul' := mul_le_mul_of_nonneg_right hmargin' hpp
    have hprevle : P.coeff k≤P.coeff (k+1) := by
      by_contra hn
      have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show (0:ℤ)<(k:ℤ)+1 by positivity)
      nlinarith
    linarith [(hS k).2,(hS (k+1)).1]

/-- Weighted reference coefficients are nonincreasing after the explicit
two-thirds bound. -/
theorem reference_suffix {P : Polynomial ℤ} {m : ℕ}
    (h : RankBounds P m) (k : ℕ) (hk : 2*m≤3*k+1) :
    P.coeff (k+1)≤P.coeff k := by
  have hmargin : 2*((m:ℤ)-(k:ℤ))≤(k:ℤ)+1 := by omega
  have hm := mul_le_mul_of_nonneg_right hmargin (h.1 k)
  have hupper := (h.2 k).2
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show (0:ℤ)<(k:ℤ)+1 by positivity)
  nlinarith

end ShortSpider
