import ShortSpider.SmallModeStep

namespace ShortSpider
open Polynomial
noncomputable section

def highCoeff (b k : ℕ) : ℝ := ((high^b).coeff k:ℝ)

def ratioStep (b n : ℝ) : ℕ→ℝ
  | 0 => 1
  | j+1 => ratioStep b n j*(2*(b-n-(j:ℝ))/(n+(j:ℝ)+1))

theorem pure_high_recurrence (b k : ℕ) :
    ((k:ℝ)+1)*highCoeff b (k+1)=2*((b:ℝ)-k)*highCoeff b k := by
  have h := count_coeff_derivative 0 b k
  have ht := count_coeff_total 0 b k
  have h₀ : lowCountPoly 0 b=0 := by simp [lowCountPoly]
  rw [h₀,coeff_zero,zero_add] at ht
  rw [h₀,coeff_zero,sub_zero,ht] at h
  simp only [Nat.cast_zero,zero_add] at h
  have h' : ((k:ℝ)+1)*((weighted 0 b).coeff (k+1):ℝ)=
      2*(b:ℝ)*((weighted 0 b).coeff k:ℝ)-2*((k:ℝ)*((weighted 0 b).coeff k:ℝ)) := by exact_mod_cast h
  simp only [weighted,pow_zero,one_mul] at h'
  unfold highCoeff
  nlinarith only [h']

theorem high_ratio_window (b n j : ℕ) :
    highCoeff b (n+j)=highCoeff b n*ratioStep b n j := by
  induction j with
  | zero => simp [ratioStep]
  | succ j ih =>
    have h := pure_high_recurrence b (n+j)
    rw [show n+j+1=n+(j+1) by omega,ih] at h
    push_cast at h
    rw [ratioStep]
    have hp : 0 < (n:ℝ)+(j:ℝ)+1 := by positivity
    apply (mul_left_cancel₀ (ne_of_gt hp))
    field_simp
    nlinarith only [h]

def poly4 (u₀ u₁ u₂ u₃ u₄ : ℤ) : Polynomial ℤ :=
  C u₀+C u₁*X+C u₂*X^2+C u₃*X^3+C u₄*X^4

theorem poly4_coeff_mul (P : Polynomial ℤ) (u₀ u₁ u₂ u₃ u₄ : ℤ)
    (k : ℕ) (hk : 4 ≤ k) :
    (P*poly4 u₀ u₁ u₂ u₃ u₄).coeff k =
      u₀*P.coeff k+u₁*P.coeff (k-1)+u₂*P.coeff (k-2)+u₃*P.coeff (k-3)+u₄*P.coeff (k-4) := by
  unfold poly4
  have he : P*(C u₀+C u₁*X+C u₂*X^2+C u₃*X^3+C u₄*X^4) =
      C u₀*P+C u₁*(P*X^1)+C u₂*(P*X^2)+C u₃*(P*X^3)+C u₄*(P*X^4) := by ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega : 1 ≤ k),
    if_pos (by omega : 2 ≤ k),if_pos (by omega : 3 ≤ k),if_pos hk,pow_one]
  have hh := coeff_mul_X P (k-1)
  rw [show k-1+1=k by omega] at hh
  rw [hh]
  
def normPoly4 (b n : ℝ) (u₀ u₁ u₂ u₃ u₄ : ℝ) (j : ℕ) : ℝ :=
  u₀*ratioStep b n j+u₁*ratioStep b n (j-1)+u₂*ratioStep b n (j-2)+
    u₃*ratioStep b n (j-3)+u₄*ratioStep b n (j-4)

theorem normalized_poly4 (b n j : ℕ) (u₀ u₁ u₂ u₃ u₄ : ℤ) (hj : 4 ≤ j) :
    ((high^b*poly4 u₀ u₁ u₂ u₃ u₄).coeff (n+j):ℝ) =
      highCoeff b n*normPoly4 b n u₀ u₁ u₂ u₃ u₄ j := by
  rw [poly4_coeff_mul _ _ _ _ _ _ _ (by omega)]
  push_cast
  change (u₀:ℝ)*highCoeff b (n+j)+(u₁:ℝ)*highCoeff b (n+j-1)+
    (u₂:ℝ)*highCoeff b (n+j-2)+(u₃:ℝ)*highCoeff b (n+j-3)+
    (u₄:ℝ)*highCoeff b (n+j-4)=_
  rw [show n+j-1=n+(j-1) by omega,show n+j-2=n+(j-2) by omega,
    show n+j-3=n+(j-3) by omega,show n+j-4=n+(j-4) by omega]
  simp only [high_ratio_window,normPoly4]
  ring

theorem exception_f3 (b : ℕ) : omissionPoly 3 b 0=high^b*poly4 1 4 3 1 0 := by
  rw [actual_eq_uncorrected 3 b 0 (by norm_num),uncorrected_factor]
  unfold uncorrected reference switched low high paired poly4
  norm_num
  ring

theorem exception_g3 (b : ℕ) : omissionPoly 2 (b+1) 0=high^b*poly4 1 5 7 2 0 := by
  rw [actual_eq_uncorrected 2 (b+1) 0 (by norm_num),uncorrected_factor,pow_succ]
  unfold uncorrected reference switched low high paired poly4
  norm_num
  ring

theorem exception_f4 (b : ℕ) : omissionPoly 4 b 0=high^b*poly4 1 5 6 4 1 := by
  rw [actual_eq_uncorrected 4 b 0 (by norm_num),uncorrected_factor]
  unfold uncorrected reference switched low high paired poly4
  norm_num
  ring

theorem exception_g4 (b : ℕ) : omissionPoly 3 (b+1) 0=high^b*poly4 1 6 11 7 2 := by
  rw [actual_eq_uncorrected 3 (b+1) 0 (by norm_num),uncorrected_factor,pow_succ]
  unfold uncorrected reference switched low high paired poly4
  norm_num
  ring

end
end ShortSpider
