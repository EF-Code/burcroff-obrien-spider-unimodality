import ShortSpider.RankOrder
import ShortSpider.AnalyticScalars

namespace ShortSpider
open Polynomial

def UpperRankBounds (P : Polynomial ℤ) (m : ℕ) : Prop :=
  (∀ i, 0≤P.coeff i) ∧ ∀ i : ℕ,
    ((i:ℤ)+1)*P.coeff (i+1)≤2*((m:ℤ)-(i:ℤ))*P.coeff i

theorem rankBounds_upper {P : Polynomial ℤ} {m : ℕ} (h : RankBounds P m) :
    UpperRankBounds P m := ⟨h.1,fun i => (h.2 i).2⟩

theorem upper_mul_bit {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m)
    (w : ℤ) (hw0 : 0≤w) (hw2 : w≤2) : UpperRankBounds (P*(1+C w*X)) (m+1) := by
  refine ⟨?_,?_⟩
  · rw [bitConv_coeff]
    exact bitConv_nonneg hw0 h.1
  · intro i
    cases i with
    | zero =>
      simp only [coeff_mul_bit_zero,coeff_mul_bit_succ,Nat.cast_zero,Nat.cast_succ,
        sub_zero,zero_add,one_mul]
      have h0 := h.2 0
      norm_num at h0
      have h₁ := mul_le_mul_of_nonneg_right hw2 (h.1 0)
      nlinarith only [h0,h₁]
    | succ i =>
      simp only [coeff_mul_bit_succ,Nat.cast_succ]
      have h₁ := h.2 (i+1)
      have h₂ := mul_le_mul_of_nonneg_left (h.2 i) hw0
      have h₃ := mul_le_mul_of_nonneg_right hw2 (h.1 (i+1))
      push_cast at h₁
      nlinarith only [h₁,h₂,h₃]

theorem upper_mul_quad {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m)
    (v w : ℤ) (hv0 : 0≤v) (hv4 : v≤4) (hw0 : 0≤w) (hwv : 2*w≤2*v) :
    UpperRankBounds (P*(1+C v*X+C w*X^2)) (m+2) := by
  refine ⟨?_,?_⟩
  · rw [quadConv_coeff]
    exact quadConv_nonneg h.1 hv0 hw0
  · intro i
    rw [quadConv_coeff]
    cases i with
    | zero =>
      simp only [quadConv,shift,mul_zero,add_zero,Nat.cast_zero,Nat.cast_succ,
        sub_zero,zero_add,one_mul]
      have h₀ := h.2 0
      norm_num at h₀
      have h₁ := mul_le_mul_of_nonneg_right hv4 (h.1 0)
      nlinarith only [h₀,h₁]
    | succ i =>
      cases i with
      | zero =>
        simp only [quadConv,shift,mul_zero,add_zero,Nat.cast_zero,Nat.cast_succ,
          zero_add]
        have h₁ := h.2 1
        have h₂ := mul_le_mul_of_nonneg_left (h.2 0) hv0
        have h₃ := mul_le_mul_of_nonneg_right hv4 (h.1 1)
        have h₄ := mul_le_mul_of_nonneg_right hwv (h.1 0)
        norm_num at h₁ h₂
        nlinarith only [h₁,h₂,h₃,h₄]
      | succ i =>
        simp only [quadConv,shift,Nat.cast_succ]
        have h₁ := h.2 (i+1+1)
        have h₂ := mul_le_mul_of_nonneg_left (h.2 (i+1)) hv0
        have h₃ := mul_le_mul_of_nonneg_left (h.2 i) hw0
        have h₄ := mul_le_mul_of_nonneg_right hv4 (h.1 (i+1+1))
        have h₅ := mul_le_mul_of_nonneg_right hwv (h.1 (i+1))
        push_cast at h₁ h₂
        nlinarith only [h₁,h₂,h₃,h₄,h₅]

theorem upper_append_bits {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m)
    (w : ℤ) (hw0 : 0≤w) (hw2 : w≤2) (n : ℕ) :
    UpperRankBounds (P*(1+C w*X)^n) (m+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact upper_mul_bit ih w hw0 hw2

theorem upper_append_quad {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m)
    (v w : ℤ) (hv0 : 0≤v) (hv4 : v≤4) (hw0 : 0≤w) (hwv : 2*w≤2*v) (n : ℕ) :
    UpperRankBounds (P*(1+C v*X+C w*X^2)^n) (m+2*n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    simpa [show m+2*(n+1)=m+2*n+2 by omega] using upper_mul_quad ih v w hv0 hv4 hw0 hwv

/-- Remaining polynomial's ratio at a central rank is <= 9/2.
No demand that the rank is inside support: the cross-multiplied
bound remains valid for zero coefficients. -/
theorem upper_central {P : Polynomial ℤ} {M m i : ℕ} (h : UpperRankBounds P M)
    (hMm : M≤m) (hm : 539≤m) (hi : 0 < i) (hic : 8*m≤25*i+25) :
    2*P.coeff i≤9*P.coeff (i-1) := by
  have h₀ := h.2 (i-1)
  have hidx : i-1+1=i := by omega
  rw [hidx] at h₀
  have hcast : ((i-1:ℕ):ℤ)=(i:ℤ)-1 := by omega
  rw [hcast] at h₀
  have hi' : (0:ℤ) < i := by omega
  have hmargin : 4*((M:ℤ)-(i:ℤ)+1)≤9*(i:ℤ) := by omega
  have h₁ := mul_le_mul_of_nonneg_right hmargin (h.1 (i-1))
  have h₂ := mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℤ)≤2)
  apply le_of_mul_le_mul_left _ hi'
  nlinarith only [h₁,h₂]

theorem upper_append_low {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m) (n : ℕ) :
    UpperRankBounds (P*low^n) (m+n) := by
  simpa [low] using upper_append_bits h 1 (by norm_num) (by norm_num) n

theorem upper_append_paired {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m) (n : ℕ) :
    UpperRankBounds (P*paired^n) (m+2*n) := by
  simpa [paired] using upper_append_quad h 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

theorem upper_append_fullPair {P : Polynomial ℤ} {m : ℕ} (h : UpperRankBounds P m) (n : ℕ) :
    UpperRankBounds (P*fullPair^n) (m+2*n) := by
  simpa [fullPair_eq] using upper_append_quad h 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

theorem low_one_suppression {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M≤m) (hm : 539≤m) (hi : 0 < i)
    (hic : 8*m≤25*i+25) :
    (P.coeff i:ℝ) ≤ (35/36:ℝ)*((P*low).coeff i:ℝ) := by
  have hh := upper_central h hMm hm hi hic
  have hh' : 2*(P.coeff i:ℝ)≤9*(P.coeff (i-1):ℝ) := by exact_mod_cast hh
  have hnon : 0≤(P.coeff (i-1):ℝ) := by exact_mod_cast h.1 (i-1)
  have hc := coeff_mul_bit_succ P 1 (i-1)
  rw [show i-1+1=i by omega] at hc
  simp only [C_1,one_mul] at hc
  rw [low,hc]
  push_cast
  linarith only [hh',hnon]

theorem pair_one_suppression {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hMm : M≤m) (hm : 539≤m) (hi : 2 ≤ i)
    (hic : 8*m≤25*i) :
    ((P*paired).coeff i:ℝ) ≤ (35/36:ℝ)*((P*fullPair).coeff i:ℝ) := by
  have h₁ := upper_central h hMm hm (i:=i) (by omega) (by omega)
  have h₂ := upper_central h hMm hm (i:=i-1) (by omega) (by omega)
  rw [show i-1-1=i-2 by omega] at h₂
  have h₁' : 2*(P.coeff i:ℝ)≤9*(P.coeff (i-1):ℝ) := by exact_mod_cast h₁
  have h₂' : 2*(P.coeff (i-1):ℝ)≤9*(P.coeff (i-2):ℝ) := by exact_mod_cast h₂
  have hnon : 0≤(P.coeff (i-2):ℝ) := by exact_mod_cast h.1 (i-2)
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

theorem low_pow_suppression {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 539≤m) (hi : 0 < i) (hic : 8*m≤25*i+25)
    (n : ℕ) (hMm : M+n≤m) :
    (P.coeff i:ℝ) ≤ (35/36:ℝ)^n*((P*low^n).coeff i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (by omega)
    have h₂ := low_one_suppression (upper_append_low h n) (by omega : M+n≤m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤(35/36:ℝ)^n by positivity)
    calc
      _ ≤ _ := h₁
      _ ≤ _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring

theorem pair_pow_suppression {P : Polynomial ℤ} {M m i : ℕ}
    (h : UpperRankBounds P M) (hm : 539≤m) (hi : 2 ≤ i) (hic : 8*m≤25*i)
    (n : ℕ) (hMm : M+2*n≤m) :
    ((P*paired^n).coeff i:ℝ) ≤ (35/36:ℝ)^n*((P*fullPair^n).coeff i:ℝ) := by
  induction n generalizing P M with
  | zero => simp
  | succ n ih =>
    have hP := upper_append_paired h 1
    have h₁ := ih (P:=P*paired^1) (M:=M+2*1) hP (by omega)
    have h₂ := pair_one_suppression (upper_append_fullPair h n) (by omega : M+2*n≤m) hm hi hic
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤(35/36:ℝ)^n by positivity)
    simp only [pow_one] at h₁
    calc
      _ = ((P*paired*paired^n).coeff i:ℝ) := by rw [pow_succ]; ring_nf
      _ ≤ _ := h₁
      _ = (35/36:ℝ)^n*((P*fullPair^n*paired).coeff i:ℝ) := by rw [show P*paired*fullPair^n=P*fullPair^n*paired by ring]
      _ ≤ _ := h₃
      _ = _ := by rw [pow_succ,pow_succ,← mul_assoc]; ring

theorem switched_suppression (a b c i : ℕ)
    (hm : 539≤a+b+2*c) (hi : 8*(a+b+2*c)≤25*i) :
    ((switched b c).coeff i:ℝ) ≤
      Real.exp (-((a+c:ℕ):ℝ)/36)*((reference a b c).coeff i:ℝ) := by
  let m := a+b+2*c
  have hb : UpperRankBounds (high^b) b := by
    simpa [high] using rankBounds_upper (rankBounds_pow_bit 2 (by norm_num) (by norm_num) b)
  have h₁ := pair_pow_suppression hb (m:=m) (i:=i) hm (by omega) hi c (by omega)
  have h₂ := low_pow_suppression (upper_append_fullPair hb c) (m:=m) (i:=i)
    hm (by omega) (by omega) a (by omega)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤(35/36:ℝ)^c by positivity)
  have hpol : high^b*fullPair^c*low^a=reference a b c := by
    unfold reference fullPair
    rw [mul_pow,pow_add,pow_add]
    ring
  have hnon : 0≤((reference a b c).coeff i:ℝ) := by
    exact_mod_cast (reference_rankBounds a b c).1 i
  have hexp : (35/36:ℝ)≤Real.exp (-1/36) := by
    linarith [Real.add_one_le_exp (-1/36:ℝ)]
  have hexp' : (35/36:ℝ)^(a+c)≤Real.exp (-((a+c:ℕ):ℝ)/36) := by
    calc
      _ ≤ (Real.exp (-1/36))^(a+c) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1 <;> ring
  calc
    _ ≤ _ := h₁
    _ ≤ _ := h₃
    _ = (35/36:ℝ)^(a+c)*((reference a b c).coeff i:ℝ) := by rw [hpol,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp' hnon

theorem successful_suppression (a b c i : ℕ)
    (hm : 539≤a+b+2*c) (hi : 8*(a+b+2*c)≤25*i) :
    ((successful a b c).coeff i:ℝ) ≤
      Real.exp (-((a+c:ℕ):ℝ)/36)*((reference a b c).coeff i:ℝ) := by
  have h : (successful a b c).coeff i≤(switched b c).coeff i := by
    unfold successful
    by_cases ha : a=0
    · simp only [ha,if_true,coeff_sub]
      linarith [correction_nonneg b c i]
    · simp [ha]
  exact (by exact_mod_cast h : ((successful a b c).coeff i:ℝ)≤((switched b c).coeff i:ℝ)).trans
    (switched_suppression a b c i hm hi)

end ShortSpider
