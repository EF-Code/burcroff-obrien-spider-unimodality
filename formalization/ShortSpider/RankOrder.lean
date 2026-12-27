import ShortSpider.QuadraticConv
import ShortSpider.Newton

namespace ShortSpider
open Polynomial
noncomputable section

def low : Polynomial ℤ := 1+X
def high : Polynomial ℤ := 1+2*X
def paired : Polynomial ℤ := 1+3*X+X^2
def fullPair : Polynomial ℤ := low*high

theorem fullPair_eq : fullPair=1+3*X+2*X^2 := by unfold fullPair low high; ring

theorem paired_coeff (k : ℕ) :
    paired.coeff k = if k=0 then 1 else if k=1 then 3 else if k=2 then 1 else 0 := by
  simp [paired,coeff_add,coeff_one,coeff_X_pow,coeff_X,coeff_C_mul]
  split <;> split <;> split <;> omega

theorem fullPair_coeff (k : ℕ) :
    fullPair.coeff k = if k=0 then 1 else if k=1 then 3 else if k=2 then 2 else 0 := by
  simp [fullPair_eq,coeff_add,coeff_one,coeff_X_pow,coeff_X,coeff_C_mul]
  split <;> split <;> split <;> omega

theorem lr_paired_fullPair : LR paired.coeff fullPair.coeff := by
  intro i j hij
  rw [paired_coeff,paired_coeff,fullPair_coeff,fullPair_coeff]
  repeat' split <;> norm_num at * <;> omega

theorem lr_one_low : LR (1 : Polynomial ℤ).coeff low.coeff := by
  intro i j hij
  simp only [low,coeff_add,coeff_one,coeff_X]
  repeat' split <;> norm_num at * <;> omega

theorem noHoles_fullPair_pow (c : ℕ) : NoHoles (fullPair^c).coeff := by
  rw [fullPair,mul_pow]
  simpa [low,high] using noHoles_mul_pow_bit
    (P:=(1+X)^c) (by simpa using noHoles_mul_pow_bit noHoles_one (v:=1) (by norm_num) c)
    (v:=2) (by norm_num) c

theorem noHoles_paired_pow (c : ℕ) : NoHoles (paired^c).coeff := by
  simpa [paired] using noHoles_mul_pow_quad noHoles_one (v:=3) (w:=1) (by norm_num) (by norm_num) c

theorem lr_paired_pow (c : ℕ) : LR (paired^c).coeff (fullPair^c).coeff := by
  induction c with
  | zero =>
    intro i j hij
    simp [pow_zero,mul_comm]
  | succ c ih =>
    have h₁ : LR (paired^c*paired).coeff (fullPair^c*paired).coeff := by
      simpa [paired,pow_one] using
        lr_mul_pow_quad ih (v:=3) (w:=1) (by norm_num) (by norm_num) (by norm_num) 1
    have h₂ : LR (fullPair^c*paired).coeff (fullPair^c*fullPair).coeff := by
      have hh := lr_mul_pow_quad lr_paired_fullPair (v:=3) (w:=2)
        (by norm_num) (by norm_num) (by norm_num) c
      simpa [← fullPair_eq, mul_comm] using hh
    have hm : NoHoles (fullPair^c*paired).coeff := by
      simpa [paired,pow_one] using noHoles_mul_pow_quad
        (noHoles_fullPair_pow c) (v:=3) (w:=1) (by norm_num) (by norm_num) 1
    simpa only [pow_succ] using lr_trans_noHoles h₁ h₂ hm
      (by simpa only [pow_succ] using (noHoles_paired_pow (c+1)).1)
      (by simpa only [pow_succ] using (noHoles_fullPair_pow (c+1)).1)

theorem lr_one_low_pow (a : ℕ) : LR (1 : Polynomial ℤ).coeff (low^a).coeff := by
  have h := (noHoles_mul_pow_bit noHoles_one (v:=1) (by norm_num) a).1
  intro i j hij
  by_cases hj : j=0
  · have hi : i=0 := by omega
    subst i
    subst j
    exact le_rfl
  · rw [coeff_one,if_neg hj]
    rw [zero_mul]
    apply mul_nonneg
    · simp [coeff_one]
      split <;> norm_num
    · simpa [low] using h j

theorem lr_paired_with_low (a c : ℕ) :
    LR (paired^c).coeff (low^a*fullPair^c).coeff := by
  have h₁ := lr_paired_pow c
  have h₂ : LR (fullPair^c).coeff (low^a*fullPair^c).coeff := by
    simpa [← fullPair_eq] using lr_mul_pow_quad (lr_one_low_pow a)
      (v:=3) (w:=2) (by norm_num) (by norm_num) (by norm_num) c
  apply lr_trans_noHoles h₁ h₂ (noHoles_fullPair_pow c) (noHoles_paired_pow c).1
  have hh := noHoles_mul_pow_bit (noHoles_fullPair_pow c) (v:=1) (by norm_num) a
  simpa [low,mul_comm] using hh.1

def reference (a b c : ℕ) : Polynomial ℤ := low^(a+c)*high^(b+c)
def switched (b c : ℕ) : Polynomial ℤ := high^b*paired^c
def correction (b c : ℕ) : Polynomial ℤ := X^(b+c)*low^c

theorem switched_lr_reference (a b c : ℕ) :
    LR (switched b c).coeff (reference a b c).coeff := by
  have h := lr_mul_pow_bit (lr_paired_with_low a c) (w:=2) (by norm_num) b
  unfold switched reference
  rw [fullPair,mul_pow] at h
  simp only [low,high] at h ⊢
  rw [show (1+X : Polynomial ℤ)^(a+c)*(1+2*X)^(b+c) =
    (1+X)^a*((1+X)^c*(1+2*X)^c)*(1+2*X)^b by
      rw [pow_add,pow_add]; ring]
  simpa [mul_comm] using h

theorem reference_lr_correction (b c : ℕ) :
    LR (reference 0 b c).coeff (correction b c).coeff := by
  have h : LR (high^(b+c)).coeff (X^(b+c):Polynomial ℤ).coeff := by
    intro i j hij
    by_cases hi : b+c=i
    · subst i
      by_cases hj : j=b+c
      · subst j
        exact le_rfl
      · have hn : b+c<j := by omega
        have hz : (high^(b+c)).coeff j=0 := by
          have hr := rankBounds_pow_bit 2 (by norm_num) (by norm_num) (b+c)
          simpa [high] using rankBounds_zero_above hr hn
        simp [hz,hj]
    · rw [coeff_X_pow,if_neg (Ne.symm hi)]
      have hn := (rankBounds_pow_bit 2 (by norm_num) (by norm_num) (b+c)).1 i
      have hnn : 0≤(high^(b+c)).coeff i := by simpa [high] using hn
      simp only [coeff_X_pow,mul_zero]
      split <;> simp [hnn]
  have hh := lr_mul_pow_bit h (w:=1) (by norm_num) c
  simpa [reference,correction,low,mul_comm] using hh

def CoeffLE (P Q : Polynomial ℤ) : Prop := ∀ k, P.coeff k≤Q.coeff k

theorem coeffLE_mul {P Q R S : Polynomial ℤ} (hPQ : CoeffLE P Q)
    (hRS : CoeffLE R S) (hP : ∀ k, 0≤P.coeff k) (hR : ∀ k, 0≤R.coeff k) :
    CoeffLE (P*R) (Q*S) := by
  intro k
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_le_sum
  intro ij hij
  exact mul_le_mul (hPQ _) (hRS _) (hR _) ((hP _).trans (hPQ _))

theorem coeffNonneg_mul {P Q : Polynomial ℤ}
    (hP : ∀ k, 0≤P.coeff k) (hQ : ∀ k, 0≤Q.coeff k) :
    ∀ k, 0≤(P*Q).coeff k := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hP _) (hQ _))

theorem coeffNonneg_pow {P : Polynomial ℤ} (hP : ∀ k, 0≤P.coeff k)
    (n : ℕ) : ∀ k, 0≤(P^n).coeff k := by
  induction n with
  | zero => simpa using noHoles_one.1
  | succ n ih =>
    rw [pow_succ]
    exact coeffNonneg_mul ih hP

theorem coeffLE_pow {P Q : Polynomial ℤ} (h : CoeffLE P Q)
    (hP : ∀ k, 0≤P.coeff k) (n : ℕ) : CoeffLE (P^n) (Q^n) := by
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact coeffLE_mul ih h (coeffNonneg_pow hP n) hP

theorem low_nonneg : ∀ k, 0≤low.coeff k := by
  intro k
  simp [low,coeff_add,coeff_one,coeff_X]
  repeat' split <;> norm_num

theorem X_nonneg : ∀ k, 0≤(X:Polynomial ℤ).coeff k := by
  intro k
  simp [coeff_X]
  split <;> norm_num

theorem correction_le_switched (b c : ℕ) : CoeffLE (correction b c) (switched b c) := by
  have h₁ : CoeffLE (X:Polynomial ℤ) high := by
    intro k
    simp [high,coeff_add,coeff_one,coeff_C_mul,coeff_X]
    repeat' split <;> norm_num at * <;> omega
  have h₂ : CoeffLE (X*low) paired := by
    intro k
    rw [paired_coeff,show X*low=X+X^2 by unfold low; ring]
    simp [coeff_add,coeff_X,coeff_X_pow]
    repeat' split <;> norm_num at * <;> omega
  have h := coeffLE_mul (coeffLE_pow h₁ X_nonneg b)
    (coeffLE_pow h₂ (coeffNonneg_mul X_nonneg low_nonneg) c)
    (coeffNonneg_pow X_nonneg b)
    (coeffNonneg_pow (coeffNonneg_mul X_nonneg low_nonneg) c)
  simpa [correction,switched,pow_add,mul_pow,mul_assoc] using h

theorem switched_nonneg (b c : ℕ) : ∀ k, 0≤(switched b c).coeff k := by
  have h := noHoles_mul_pow_bit (noHoles_paired_pow c) (v:=2) (by norm_num) b
  simpa [switched,high,mul_comm] using h.1

theorem switched_le_reference (a b c : ℕ) : CoeffLE (switched b c) (reference a b c) := by
  intro k
  have h := switched_lr_reference a b c 0 k (Nat.zero_le _)
  have hP : (reference a b c).coeff 0=1 := by simp [reference,low,high,coeff_zero_eq_eval_zero]
  have hQ : (switched b c).coeff 0=1 := by simp [switched,high,paired,coeff_zero_eq_eval_zero]
  simpa [hP,hQ] using h

def successful (a b c : ℕ) : Polynomial ℤ :=
  switched b c - if a=0 then correction b c else 0

theorem correction_nonneg (b c : ℕ) : ∀ k, 0≤(correction b c).coeff k :=
  coeffNonneg_mul (coeffNonneg_pow X_nonneg _) (coeffNonneg_pow low_nonneg _)

theorem successful_bounded (a b c : ℕ) (k : ℕ) :
    0≤(successful a b c).coeff k ∧
      (successful a b c).coeff k≤(reference a b c).coeff k := by
  have h := switched_le_reference a b c k
  unfold successful
  by_cases ha : a=0
  · simp only [ha,if_true,coeff_sub]
    have h₁ := correction_le_switched b c k
    have h₂ := correction_nonneg b c k
    rw [ha] at h
    constructor <;> linarith
  · simp [ha]
    exact ⟨switched_nonneg b c k,h⟩

/-- The actual successful omission factor is LR-below the reference
product. This replaces the coupling-based proof of rank monotonicity
with direct, kernel-checked factor comparisons. -/
theorem successful_lr_reference (a b c : ℕ) :
    LR (successful a b c).coeff (reference a b c).coeff := by
  intro i j hij
  have h := switched_lr_reference a b c i j hij
  unfold successful
  by_cases ha : a=0
  · subst a
    simp only [if_true,coeff_sub]
    have h₂ := reference_lr_correction b c i j hij
    nlinarith only [h,h₂]
  · simpa [ha] using h

theorem omissionPoly_eq_reference (a b c : ℕ) :
    omissionPoly a b c = reference a b c + X*successful a b c := by
  simp [omissionPoly_formula,reference,successful,switched,correction,low,high,paired]

theorem omission_coeff_zero (a b c : ℕ) :
    (omissionPoly a b c).coeff 0=(reference a b c).coeff 0 := by
  rw [omissionPoly_eq_reference,coeff_add]
  simp

theorem omission_coeff_succ (a b c k : ℕ) :
    (omissionPoly a b c).coeff (k+1) =
      (reference a b c).coeff (k+1)+(successful a b c).coeff k := by
  rw [omissionPoly_eq_reference,coeff_add, mul_comm X, coeff_mul_X]

theorem reference_rankBounds (a b c : ℕ) :
    RankBounds (reference a b c) (a+b+2*c) := by
  have h := weighted_product_rankBounds (b+c) (a+c)
  simpa [reference,low,high,show a+c+(b+c)=a+b+2*c by omega] using h

theorem reference_positive (a b c k : ℕ) (hk : k≤a+b+2*c) :
    0<(reference a b c).coeff k := by
  have h := weighted_product_positive (b+c) (a+c) k (by omega)
  simpa [reference,low,high] using h

theorem omission_strict_prefix (a b c k : ℕ) (hk : 3*(k+1)≤a+b+2*c) :
    (omissionPoly a b c).coeff k<(omissionPoly a b c).coeff (k+1) :=
  strict_prefix_from_rankBounds (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega))
    (successful a b c).coeff (omissionPoly a b c).coeff
    (successful_bounded a b c) (omission_coeff_zero a b c) (omission_coeff_succ a b c) k hk

theorem successful_suffix (a b c k : ℕ) (hk : 2*(a+b+2*c)≤3*k+1) :
    (successful a b c).coeff (k+1) ≤ (successful a b c).coeff k := by
  let P := reference a b c
  let S := successful a b c
  have hr := reference_rankBounds a b c
  have hP := reference_suffix hr k hk
  have hS := successful_lr_reference a b c k (k+1) (by omega)
  by_cases hpos : k≤a+b+2*c
  · have hp := reference_positive a b c k hpos
    have hmul := mul_le_mul_of_nonneg_left hP (successful_bounded a b c k).1
    exact le_of_mul_le_mul_right (hS.trans hmul) hp
  · have hz := rankBounds_zero_above hr (i:=k+1) (by omega)
    have hz' := (successful_bounded a b c (k+1)).2
    rw [hz] at hz'
    exact hz'.trans (successful_bounded a b c k).1

theorem omission_suffix (a b c k : ℕ) (hk : 2*(a+b+2*c)≤3*k+1) :
    (omissionPoly a b c).coeff (k+2)≤(omissionPoly a b c).coeff (k+1) := by
  rw [omission_coeff_succ,omission_coeff_succ]
  exact add_le_add (reference_suffix (reference_rankBounds a b c) (k+1) (by omega))
    (successful_suffix a b c k hk)

end
end ShortSpider
