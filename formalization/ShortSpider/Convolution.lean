import ShortSpider.Modes
import ShortSpider.WeightedBounds

namespace ShortSpider
open Polynomial

def bitConv (w : ℤ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  f k + w * shift f k

theorem bitConv_nonneg {w : ℤ} (hw : 0 ≤ w) {f : ℕ → ℤ}
    (hf : ∀ k, 0 ≤ f k) : ∀ k, 0 ≤ bitConv w f k := by
  rintro (_ | k)
  · simpa [bitConv,shift] using hf 0
  · exact add_nonneg (hf _) (mul_nonneg hw (hf _))

/-- Any nonnegative linear convolution preserves global LR order.
The four summands in the expanded determinant have ordered indices;
no positivity or division at endpoints is required. -/
theorem lr_bitConv {f g : ℕ → ℤ} (h : LR f g) {w : ℤ} (hw : 0 ≤ w) :
    LR (bitConv w f) (bitConv w g) := by
  intro i j hij
  by_cases he : i=j
  · subst j
    exact le_rfl
  · have hij' : i<j := lt_of_le_of_ne hij he
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have h₁ := h 0 (j+1) (by omega)
        have h₂ := mul_le_mul_of_nonneg_left (h 0 j (by omega)) hw
        simp only [bitConv,shift,mul_zero,add_zero]
        nlinarith [h₁,h₂]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have h₁ := h (i+1) (j+1) (by omega)
        have h₂ := mul_le_mul_of_nonneg_left (h i j (by omega)) (sq_nonneg w)
        have h₃ := mul_le_mul_of_nonneg_left (h (i+1) j (by omega)) hw
        have h₄ := mul_le_mul_of_nonneg_left (h i (j+1) (by omega)) hw
        simp only [bitConv,shift]
        nlinarith [h₁,h₂,h₃,h₄]

theorem bitConv_shift (w : ℤ) (f : ℕ → ℤ) :
    bitConv w (shift f) = shift (bitConv w f) := by
  funext k
  cases k with
  | zero => simp [bitConv,shift]
  | succ k => cases k <;> rfl

theorem bitConv_coeff (P : Polynomial ℤ) (w : ℤ) :
    (P*(1+C w*X)).coeff = bitConv w P.coeff := by
  funext k
  cases k with
  | zero => simp [coeff_mul_bit_zero,bitConv,shift]
  | succ k => exact coeff_mul_bit_succ P w k

theorem lr_mul_pow_bit {P Q : Polynomial ℤ} (h : LR P.coeff Q.coeff)
    {w : ℤ} (hw : 0≤w) (n : ℕ) :
    LR (P*(1+C w*X)^n).coeff (Q*(1+C w*X)^n).coeff := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc,bitConv_coeff,bitConv_coeff]
    exact lr_bitConv ih hw

theorem coeff_shift (P : Polynomial ℤ) : (P*X).coeff = shift P.coeff := by
  funext k
  cases k with
  | zero => simp [shift]
  | succ k => simp [shift,coeff_mul_X]

theorem lc_mul_pow_bit {P : Polynomial ℤ}
    (h : LR P.coeff (shift P.coeff)) {w : ℤ} (hw : 0≤w) (n : ℕ) :
    LR (P*(1+C w*X)^n).coeff (shift (P*(1+C w*X)^n).coeff) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,bitConv_coeff,← bitConv_shift]
    exact lr_bitConv ih hw

end ShortSpider
