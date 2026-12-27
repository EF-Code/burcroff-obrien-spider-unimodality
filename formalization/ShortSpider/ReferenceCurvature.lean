import ShortSpider.AllDegreeLC
import Mathlib.Algebra.Polynomial.Derivative

namespace ShortSpider
open Polynomial
noncomputable section

def weighted (q p : ℕ) : Polynomial ℤ := low^q*high^p
def lowRest (q p : ℕ) : Polynomial ℤ := weighted (q-1) p
def highRest (q p : ℕ) : Polynomial ℤ := weighted q (p-1)
def lowCountPoly (q p : ℕ) : Polynomial ℤ := C (q:ℤ)*X*lowRest q p
def highCountPoly (q p : ℕ) : Polynomial ℤ := C (2*(p:ℤ))*X*highRest q p

theorem weighted_rankBounds (q p : ℕ) : RankBounds (weighted q p) (q+p) := by
  simpa [weighted,low,high] using weighted_product_rankBounds p q

theorem weighted_positive (q p i : ℕ) (hi : i  ≤  q+p) : 0  <  (weighted q p).coeff i := by
  simpa [weighted,low,high] using weighted_product_positive p q i hi

theorem weighted_lr_shift (q p : ℕ) : LR (weighted q p).coeff (shift (weighted q p).coeff) := by
  have h := lc_mul_pow_bit lr_one_shift (w:=1) (by norm_num) q
  have h' := lc_mul_pow_bit h (w:=2) (by norm_num) p
  simpa [weighted,low,high] using h'

theorem weighted_split_low (q p : ℕ) (hq : 0  <  q) :
    weighted q p=lowRest q p*low := by
  unfold weighted lowRest
  rw [show q=q-1+1 by omega,pow_succ]
  have he : q-1+1-1=q-1 := by omega
  rw [he]
  unfold weighted
  ring

theorem weighted_split_high (q p : ℕ) (hp : 0  <  p) :
    weighted q p=highRest q p*high := by
  unfold weighted highRest
  rw [show p=p-1+1 by omega,pow_succ]
  have he : p-1+1-1=p-1 := by omega
  rw [he]
  unfold weighted
  ring

theorem weighted_derivative (q p : ℕ) :
    derivative (weighted q p) = C (q:ℤ)*lowRest q p + C (2*(p:ℤ))*highRest q p := by
  unfold weighted lowRest highRest low high
  unfold weighted low high
  simp [derivative_mul,derivative_pow,derivative_add,derivative_X,derivative_C_mul]
  ring

theorem count_total (q p : ℕ) :
    lowCountPoly q p + highCountPoly q p = X*derivative (weighted q p) := by
  rw [weighted_derivative]
  unfold lowCountPoly highCountPoly
  ring

theorem lowCount_relation (q p : ℕ) :
    C (q:ℤ)*weighted q p = C (q:ℤ)*lowRest q p+lowCountPoly q p := by
  by_cases hq : q=0
  · subst q; simp [lowCountPoly]
  · rw [weighted_split_low q p (by omega)]
    unfold lowCountPoly low
    ring

theorem highCount_relation (q p : ℕ) :
    C (2*(p:ℤ))*weighted q p = C (2*(p:ℤ))*highRest q p+2*highCountPoly q p := by
  by_cases hp : p=0
  · subst p; simp [highCountPoly]
  · rw [weighted_split_high q p (by omega)]
    unfold highCountPoly high
    ring

theorem count_derivative (q p : ℕ) :
    derivative (weighted q p) =
      C ((q:ℤ)+2*(p:ℤ))*weighted q p - lowCountPoly q p - 2*highCountPoly q p := by
  rw [weighted_derivative, C_add,add_mul,lowCount_relation,highCount_relation]
  ring

theorem count_coeff_total (q p i : ℕ) :
    (lowCountPoly q p).coeff i+(highCountPoly q p).coeff i =
      (i:ℤ)*(weighted q p).coeff i := by
  have h := congrArg (fun P : Polynomial ℤ => P.coeff i) (count_total q p)
  simp only [coeff_add] at h
  cases i with
  | zero => simpa using h
  | succ i =>
    rw [mul_comm X,coeff_mul_X,coeff_derivative] at h
    simpa [mul_comm] using h

theorem count_coeff_derivative (q p i : ℕ) :
    ((i:ℤ)+1)*(weighted q p).coeff (i+1) =
      ((q:ℤ)+2*(p:ℤ))*(weighted q p).coeff i-
        (lowCountPoly q p).coeff i-2*(highCountPoly q p).coeff i := by
  have h := congrArg (fun P : Polynomial ℤ => P.coeff i) (count_derivative q p)
  dsimp only at h
  rw [coeff_derivative,coeff_sub,coeff_sub,coeff_C_mul] at h
  have htwo : (2*highCountPoly q p).coeff i=2*(highCountPoly q p).coeff i := by
    rw [show (2:Polynomial ℤ)=C 2 by norm_num,coeff_C_mul]
  rw [htwo] at h
  push_cast at h
  simpa [mul_comm] using h

theorem lr_bitConv_shift_self {f : ℕ→ℤ} {w : ℤ} (h : LR f (shift f)) :
    LR (bitConv w f) (shift f) := by
  intro i j hij
  have hh := h i j hij
  unfold bitConv
  nlinarith only [hh]

theorem weighted_lr_lowCount (q p : ℕ) :
    LR (weighted q p).coeff (lowCountPoly q p).coeff := by
  by_cases hq : q=0
  · subst q; intro i j hij; simp [lowCountPoly]
  · have h := lr_bitConv_shift_self (w:=1) (weighted_lr_shift (q-1) p)
    change LR (bitConv 1 (lowRest q p).coeff) (shift (lowRest q p).coeff) at h
    rw [← bitConv_coeff] at h
    simp only [C_1,one_mul] at h
    change LR (lowRest q p*low).coeff (shift (lowRest q p).coeff) at h
    rw [← weighted_split_low q p (by omega)] at h
    intro i j hij
    have hh := mul_le_mul_of_nonneg_left (h i j hij) (show 0  ≤  (q:ℤ) by positivity)
    simp only [lowCountPoly,mul_assoc,coeff_C_mul,mul_comm X,coeff_shift]
    nlinarith only [hh]

theorem weighted_lr_highCount (q p : ℕ) :
    LR (weighted q p).coeff (highCountPoly q p).coeff := by
  by_cases hp : p=0
  · subst p; intro i j hij; simp [highCountPoly]
  · have h := lr_bitConv_shift_self (w:=2) (weighted_lr_shift q (p-1))
    change LR (bitConv 2 (highRest q p).coeff) (shift (highRest q p).coeff) at h
    rw [← bitConv_coeff] at h
    change LR (highRest q p*high).coeff (shift (highRest q p).coeff) at h
    rw [← weighted_split_high q p (by omega)] at h
    intro i j hij
    have hh := mul_le_mul_of_nonneg_left (h i j hij) (show 0  ≤  2*(p:ℤ) by positivity)
    simp only [highCountPoly,mul_assoc,coeff_C_mul,mul_comm X,coeff_shift]
    nlinarith only [hh]

def lowCount (q p i : ℕ) : ℝ := ((lowCountPoly q p).coeff i:ℝ)/((weighted q p).coeff i:ℝ)
def highCount (q p i : ℕ) : ℝ := ((highCountPoly q p).coeff i:ℝ)/((weighted q p).coeff i:ℝ)
def vacancy (q p i : ℕ) : ℝ := (q:ℝ)+2*(p:ℝ)-(i:ℝ)-highCount q p i

theorem counts_sum (q p i : ℕ) (hi : i  ≤  q+p) :
    lowCount q p i+highCount q p i=i := by
  have hp : 0  <  ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hi
  have hh : ((lowCountPoly q p).coeff i:ℝ)+((highCountPoly q p).coeff i:ℝ)=
    (i:ℝ)*((weighted q p).coeff i:ℝ) := by exact_mod_cast count_coeff_total q p i
  unfold lowCount highCount
  rw [← add_div,hh,mul_div_cancel_right₀ _ (ne_of_gt hp)]

theorem lowCount_mono (q p i : ℕ) (hi : i  <  q+p) : lowCount q p i  ≤  lowCount q p (i+1) := by
  have hp : 0  <  ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i (by omega)
  have hp' : 0  <  ((weighted q p).coeff (i+1):ℝ) := by exact_mod_cast weighted_positive q p (i+1) (by omega)
  unfold lowCount
  apply (div_le_div_iff₀ hp hp').2
  have hh := weighted_lr_lowCount q p i (i+1) (by omega)
  exact_mod_cast (by simpa only [mul_comm] using hh : (lowCountPoly q p).coeff i*(weighted q p).coeff (i+1)  ≤  (lowCountPoly q p).coeff (i+1)*(weighted q p).coeff i)

theorem highCount_mono (q p i : ℕ) (hi : i  <  q+p) : highCount q p i  ≤  highCount q p (i+1) := by
  have hp : 0  <  ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i (by omega)
  have hp' : 0  <  ((weighted q p).coeff (i+1):ℝ) := by exact_mod_cast weighted_positive q p (i+1) (by omega)
  unfold highCount
  apply (div_le_div_iff₀ hp hp').2
  have hh := weighted_lr_highCount q p i (i+1) (by omega)
  exact_mod_cast (by simpa only [mul_comm] using hh : (highCountPoly q p).coeff i*(weighted q p).coeff (i+1)  ≤  (highCountPoly q p).coeff (i+1)*(weighted q p).coeff i)

theorem vacancy_drop (q p i : ℕ) (hi : i  <  q+p) :
    1  ≤  vacancy q p i-vacancy q p (i+1) ∧ vacancy q p i-vacancy q p (i+1)  ≤  2 := by
  have h₁ := counts_sum q p i (by omega)
  have h₂ := counts_sum q p (i+1) (by omega)
  have h₃ := lowCount_mono q p i hi
  have h₄ := highCount_mono q p i hi
  unfold vacancy
  push_cast at h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem vacancy_identity (q p i : ℕ) (hi : i  ≤  q+p) :
    vacancy q p i * ((weighted q p).coeff i:ℝ) =
      ((i:ℝ)+1)*((weighted q p).coeff (i+1):ℝ) := by
  have hp : 0  <  ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hi
  have h₁ := counts_sum q p i hi
  have h₂ : ((i:ℝ)+1)*((weighted q p).coeff (i+1):ℝ) =
      ((q:ℝ)+2*(p:ℝ))*((weighted q p).coeff i:ℝ)-
        ((lowCountPoly q p).coeff i:ℝ)-2*((highCountPoly q p).coeff i:ℝ) := by
    exact_mod_cast count_coeff_derivative q p i
  have h₃ := congrArg (fun x : ℝ => x*((weighted q p).coeff i:ℝ)) h₁
  dsimp only at h₃
  unfold lowCount highCount at h₃
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hp),div_mul_cancel₀ _ (ne_of_gt hp)] at h₃
  unfold vacancy highCount
  rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hp)]
  nlinarith only [h₂,h₃]

theorem vacancy_bounds (q p i : ℕ) (hi : i  ≤  q+p) :
    (q:ℝ)+p-i  ≤  vacancy q p i ∧ vacancy q p i  ≤  2*((q:ℝ)+p-i) := by
  have hp : 0  <  ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hi
  have h := (weighted_rankBounds q p).2 i
  have h₁ : ((q:ℝ)+p-i)*((weighted q p).coeff i:ℝ)  ≤  ((i:ℝ)+1)*((weighted q p).coeff (i+1):ℝ) := by
    exact_mod_cast h.1
  have h₂ : ((i:ℝ)+1)*((weighted q p).coeff (i+1):ℝ)  ≤  2*((q:ℝ)+p-i)*((weighted q p).coeff i:ℝ) := by
    exact_mod_cast h.2
  rw [← vacancy_identity q p i hi] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right h₁ hp,le_of_mul_le_mul_right h₂ hp⟩

def invRankRatio (q p i : ℕ) : ℝ :=
    ((weighted q p).coeff (i-1):ℝ)/((weighted q p).coeff i:ℝ)

theorem invRank_identity (q p i : ℕ) (hi : 0  <  i) (hi' : i  ≤  q+p) :
    invRankRatio q p i=(i:ℝ)/vacancy q p (i-1) := by
  have hv := vacancy_identity q p (i-1) (by omega)
  have hi₁ : i-1+1=i := by omega
  rw [hi₁,Nat.cast_sub (by omega : 1 ≤ i)] at hv
  norm_num at hv
  have hp : 0 < ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hi'
  have hvl := (vacancy_bounds q p (i-1) (by omega)).1
  rw [Nat.cast_sub (by omega : 1 ≤ i)] at hvl
  norm_num at hvl
  have hqp : (i:ℝ) ≤ (q:ℝ)+p := by exact_mod_cast hi'
  have hvp : 0 < vacancy q p (i-1) := by linarith
  unfold invRankRatio
  apply (div_eq_div_iff (ne_of_gt hp) (ne_of_gt hvp)).2
  nlinarith only [hv]

theorem invRank_curvature (q p i : ℕ)
    (hi : 0 < i) (hlo : 8*(q+p) ≤ 25*i) (hhi : 25*(i+1) ≤ 17*(q+p)) :
    1/(2*((q+p:ℕ):ℝ)) ≤ invRankRatio q p (i+1)-invRankRatio q p i ∧
      invRankRatio q p (i+1)-invRankRatio q p i ≤ 17/((q+p:ℕ):ℝ) := by
  have hdeg : i+1 ≤ q+p := by omega
  have hM : 0 < ((q+p:ℕ):ℝ) := by exact_mod_cast (show 0 < q+p by omega)
  have hIhi : (i:ℝ) ≤ 68*((q+p:ℕ):ℝ)/100 := by
    have hh : 25*((i:ℝ)+1) ≤ 17*((q+p:ℕ):ℝ) := by exact_mod_cast hhi
    linarith
  have hE := vacancy_bounds q p i (by omega)
  have hD := vacancy_bounds q p (i-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ i)] at hD
  have hgap := vacancy_drop q p (i-1) (by omega)
  rw [show i-1+1=i by omega] at hgap
  rw [invRank_identity q p (i+1) (by omega) hdeg,
    invRank_identity q p i hi (by omega),show i+1-1=i by omega]
  push_cast
  apply Analytic.inverse_ratio_difference
  · exact_mod_cast (show 0 < q+p by omega)
  · positivity
  · push_cast at hIhi
    linarith
  · push_cast at hIhi
    linarith [hD.1]
  · push_cast at hIhi
    linarith [hE.1]
  · exact hgap.1
  · exact hgap.2
  · linarith [hE.2]

end
end ShortSpider
