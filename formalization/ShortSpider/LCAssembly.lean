import ShortSpider.RankOrder
import ShortSpider.Closure

namespace ShortSpider
open Polynomial

def SeqLC (f : ℕ→ℤ) : Prop := ∀ k, f k*f (k+2)≤f (k+1)^2

theorem seqLC_of_lr_shift {f : ℕ→ℤ} (h : LR f (shift f)) : SeqLC f := by
  intro k
  have hh := h (k+1) (k+2) (by omega)
  simpa [shift,pow_two,mul_comm] using hh

theorem lr_one_shift : LR (1:Polynomial ℤ).coeff (shift (1:Polynomial ℤ).coeff) := by
  intro i j hij
  by_cases he : i=j
  · subst j
    exact le_rfl
  cases j with
  | zero => omega
  | succ j =>
    rw [coeff_one,if_neg (Nat.succ_ne_zero j),zero_mul]
    cases i with
    | zero => simp [shift,coeff_one]; split <;> norm_num
    | succ i => simp [shift,coeff_one]

theorem switched_lr_shift (b c : ℕ) :
    LR (switched b c).coeff (shift (switched b c).coeff) := by
  have h : LR (paired^c).coeff (shift (paired^c).coeff) := by
    simpa [paired] using lc_mul_pow_quad lr_one_shift
      (v:=3) (w:=1) (by norm_num) (by norm_num) (by norm_num) c
  have h' := lc_mul_pow_bit h (w:=2) (by norm_num) b
  simpa [switched,high,mul_comm] using h'

theorem switched_lc (b c : ℕ) : SeqLC (switched b c).coeff :=
  seqLC_of_lr_shift (switched_lr_shift b c)

/-- Generic determinant of P+zS. If S is individually LC and lies
below P in relative rank, the Newton reserve of P need only dominate
the single remaining possible negative mixed term. -/
theorem mixed_lc_reserve {P₀ P₁ P₂ S₀ S₁ S₂ : ℝ}
    (hS : S₀*S₂≤S₁^2)
    (hLR : P₀*S₂≤P₁*S₁)
    (hpos : 0≤P₁*S₁)
    (hreserve : P₂*S₀≤P₁^2-P₀*P₂) :
    (P₀+S₀)*(P₂+S₂)≤(P₁+S₁)^2 := by
  nlinarith only [hS,hreserve,hLR,hpos]

end ShortSpider
