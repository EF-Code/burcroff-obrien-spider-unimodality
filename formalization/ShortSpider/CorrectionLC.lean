import ShortSpider.LCAssembly
import ShortSpider.Suppression

namespace ShortSpider
open Polynomial

/-- Lower bound on rank deletion in the paired factors, written in
forward ranks of the original polynomial. d is the maximal rank and
t the threshold beyond which at least i−t pairs are full. -/
def PairDeletion (P : Polynomial ℤ) (d t : ℕ) : Prop :=
  (∀ i, 0 ≤ P.coeff i) ∧ ∀ i : ℕ,
    3*((i:ℤ)+1-(t:ℤ))*P.coeff (i+1)  ≤  ((d:ℤ)-(i:ℤ))*P.coeff i

theorem pairDeletion_one : PairDeletion 1 0 0 := by
  refine ⟨noHoles_one.1,?_⟩
  intro i
  cases i <;> simp [coeff_one]

theorem pairDeletion_high {P : Polynomial ℤ} {d t : ℕ} (h : PairDeletion P d t) :
    PairDeletion (P*high) (d+1) (t+1) := by
  refine ⟨coeffNonneg_mul h.1 (fun k => ?_),?_⟩
  · have hh := (rankBounds_pow_bit 2 (by norm_num) (by norm_num) 1).1 k
    simpa [high] using hh
  · intro i
    unfold high
    rw [show (2:Polynomial ℤ)=C 2 by norm_num]
    cases i with
    | zero =>
      simp only [coeff_mul_bit_succ,coeff_mul_bit_zero,Nat.cast_zero,Nat.cast_succ,zero_add,sub_zero]
      have h₁ := h.2 0
      norm_num at h₁
      have h₂ := mul_nonneg (show (0:ℤ) ≤ t by positivity) (h.1 0)
      have h₃ := h.1 0
      have h₄ := h.1 1
      nlinarith only [h₁,h₂,h₃,h₄]
    | succ i =>
      simp only [coeff_mul_bit_succ,Nat.cast_succ]
      have h₁ := h.2 (i+1)
      have h₂ := mul_le_mul_of_nonneg_left (h.2 i) (by norm_num : (0:ℤ) ≤ 2)
      have h₃ := h.1 (i+1)
      have h₄ := h.1 (i+2)
      push_cast at h₁
      nlinarith only [h₁,h₂,h₃,h₄]

theorem pairDeletion_paired {P : Polynomial ℤ} {d t : ℕ} (h : PairDeletion P d t) :
    PairDeletion (P*paired) (d+2) (t+1) := by
  refine ⟨coeffNonneg_mul h.1 (by simpa using (noHoles_paired_pow 1).1),?_⟩
  intro i
  unfold paired
  rw [show (3:Polynomial ℤ)=C 3 by norm_num,show (X^2:Polynomial ℤ)=C 1*X^2 by simp,quadConv_coeff]
  cases i with
  | zero =>
    simp only [quadConv,shift,mul_zero,add_zero,Nat.cast_zero,Nat.cast_succ,zero_add,sub_zero]
    have h₁ := h.2 0
    norm_num at h₁
    have h₂ := mul_nonneg (show (0:ℤ) ≤ t by positivity) (h.1 0)
    have h₃ := h.1 0
    have h₄ := h.1 1
    nlinarith only [h₁,h₂,h₃,h₄]
  | succ i =>
    cases i with
    | zero =>
      simp only [quadConv,shift,mul_zero,add_zero,one_mul,Nat.cast_zero,Nat.cast_succ,zero_add]
      have h₁ := h.2 1
      have h₂ := mul_le_mul_of_nonneg_left (h.2 0) (by norm_num : (0:ℤ) ≤ 3)
      have h₃ := h.1 1
      have h₄ := h.1 2
      have h₅ := mul_nonneg (show (0:ℤ) ≤ t by positivity) (h.1 0)
      norm_num at h₁ h₂
      nlinarith only [h₁,h₂,h₃,h₄,h₅]
    | succ i =>
      simp only [quadConv,shift,one_mul,Nat.cast_succ]
      have h₁ := h.2 (i+1+1)
      have h₂ := mul_le_mul_of_nonneg_left (h.2 (i+1)) (by norm_num : (0:ℤ) ≤ 3)
      have h₃ := h.2 i
      have h₄ := h.1 (i+1+1)
      have h₅ := h.1 (i+1+1+1)
      have h₆ := h.1 (i+1)
      push_cast at h₁ h₂
      nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem switched_pairDeletion (b c : ℕ) :
    PairDeletion (switched b c) (b+2*c) (b+c) := by
  have hb : PairDeletion (high^b) b b := by
    induction b with
    | zero => simpa using pairDeletion_one
    | succ b ih => rw [pow_succ]; exact pairDeletion_high ih
  induction c with
  | zero => simpa [switched] using hb
  | succ c ih =>
    unfold switched at *
    rw [pow_succ,← mul_assoc]
    simpa [show b+2*(c+1)=b+2*c+2 by omega, Nat.add_assoc] using pairDeletion_paired ih

theorem switched_positive (b c i : ℕ) (hi : i ≤ b+2*c) :
    0 < (switched b c).coeff i := by
  have h₁ : CoeffLE low high := by
    intro k
    simp [low,high,coeff_add,coeff_one,coeff_X,coeff_C_mul]
    repeat' split <;> norm_num at * <;> omega
  have h₂ : CoeffLE (low^2) paired := by
    intro k
    rw [paired_coeff,show low^2=1+2*X+X^2 by unfold low; ring]
    simp [coeff_add,coeff_one,coeff_X,coeff_X_pow,coeff_C_mul]
    repeat' split <;> norm_num at * <;> omega
  have h := coeffLE_mul (coeffLE_pow h₁ low_nonneg b)
    (coeffLE_pow h₂ (coeffNonneg_pow low_nonneg 2) c)
    (coeffNonneg_pow low_nonneg b) (coeffNonneg_pow (coeffNonneg_pow low_nonneg 2) c) i
  have hh : low^b*(low^2)^c=low^(b+2*c) := by rw [← pow_mul,← pow_add]
  rw [hh] at h
  have hpos := weighted_product_positive 0 (b+2*c) i (by omega)
  have hpos' : 0 < (low^(b+2*c)).coeff i := by simpa [low] using hpos
  exact hpos'.trans_le h

theorem switched_zero_above (b c i : ℕ) (hi : b+2*c  <  i) :
    (switched b c).coeff i=0 := by
  have hb : UpperRankBounds (high^b) b := by
    simpa [high] using rankBounds_upper (rankBounds_pow_bit 2 (by norm_num) (by norm_num) b)
  have h : UpperRankBounds (switched b c) (b+2*c) := upper_append_paired hb c
  -- Use the generic signed upper bound directly.
  have hu := h.2 i
  have hneg : (↑(b+2*c:ℕ):ℤ)-(i:ℤ) < 0 := by omega
  by_contra he
  have hp : 0 < (switched b c).coeff i := lt_of_le_of_ne (h.1 i) (Ne.symm he)
  have hn := mul_neg_of_neg_of_pos hneg hp
  have hn' := mul_nonneg (show (0:ℤ) ≤ (i:ℤ)+1 by positivity) (h.1 (i+1))
  nlinarith only [hu,hn,hn']

theorem correction_coeff (b c i : ℕ) :
    (correction b c).coeff i = if b+c ≤ i then (Nat.choose c (i-(b+c)):ℤ) else 0 := by
  simp [correction,low,coeff_X_pow_mul',coeff_one_add_X_pow]

theorem correction_adjacent (b c i : ℕ) (hlo : b+c ≤ i) (hhi : i ≤ b+2*c) :
    ((i:ℤ)+1-((b+c:ℕ):ℤ))*(correction b c).coeff (i+1)=
      (↑(b+2*c:ℕ)-(i:ℤ))*(correction b c).coeff i := by
  rw [correction_coeff,correction_coeff,if_pos hlo,if_pos (by omega : b+c ≤ i+1)]
  have h := Nat.choose_succ_right_eq c (i-(b+c))
  have h' : ((Nat.choose c (i-(b+c)+1):ℕ):ℤ)*((i-(b+c)+1:ℕ):ℤ) =
      ((Nat.choose c (i-(b+c)):ℕ):ℤ)*((c-(i-(b+c)):ℕ):ℤ) := by exact_mod_cast h
  rw [show i+1-(b+c)=i-(b+c)+1 by omega]
  push_cast at h' ⊢
  rw [Nat.cast_sub hlo,Nat.cast_sub (by omega : i-(b+c) ≤ c),Nat.cast_sub hlo] at h'
  push_cast at h'
  nlinarith only [h']

noncomputable def exclRatio (b c i : ℕ) : ℝ :=
  ((correction b c).coeff i:ℝ)/((switched b c).coeff i:ℝ)

theorem exclRatio_bounds (b c i : ℕ) (hi : i ≤ b+2*c) :
    0 ≤ exclRatio b c i ∧ exclRatio b c i ≤ 1 := by
  have hpos : 0 < ((switched b c).coeff i:ℝ) := by exact_mod_cast switched_positive b c i hi
  have hc : 0 ≤ ((correction b c).coeff i:ℝ) := by exact_mod_cast correction_nonneg b c i
  have hle : ((correction b c).coeff i:ℝ) ≤ ((switched b c).coeff i:ℝ) := by exact_mod_cast correction_le_switched b c i
  exact ⟨div_nonneg hc hpos.le,(div_le_one hpos).2 hle⟩

theorem exclRatio_growth (b c i : ℕ) (hi : i  <  b+2*c) :
    3*exclRatio b c i ≤ exclRatio b c (i+1) := by
  by_cases hlo : b+c ≤ i
  · have h₁ := correction_adjacent b c i hlo (by omega)
    have h₂ := (switched_pairDeletion b c).2 i
    have h₃ : 0 ≤ (correction b c).coeff (i+1) := correction_nonneg b c _
    have h₄ : 0 < (switched b c).coeff i := switched_positive b c i (by omega)
    have h₅ : 0 < (switched b c).coeff (i+1) := switched_positive b c (i+1) (by omega)
    have hw : 0 < ↑(b+2*c:ℕ)-(i:ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_right h₂ h₃
    have hcross : 3*(correction b c).coeff i*(switched b c).coeff (i+1)
         ≤ (correction b c).coeff (i+1)*(switched b c).coeff i := by
      apply le_of_mul_le_mul_left _ hw
      nlinarith only [hmul,congrArg (fun x : ℤ => 3*x*(switched b c).coeff (i+1)) h₁]
    have hc : 3*((correction b c).coeff i:ℝ)*((switched b c).coeff (i+1):ℝ)
         ≤ ((correction b c).coeff (i+1):ℝ)*((switched b c).coeff i:ℝ) := by exact_mod_cast hcross
    have h₄' : 0 < ((switched b c).coeff i:ℝ) := by exact_mod_cast h₄
    have h₅' : 0 < ((switched b c).coeff (i+1):ℝ) := by exact_mod_cast h₅
    unfold exclRatio
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ h₄' h₅').2 hc
  · have hz : (correction b c).coeff i=0 := by simp [correction_coeff,hlo]
    have hn := (exclRatio_bounds b c (i+1) (by omega)).1
    simpa [exclRatio,hz] using hn

theorem exclRatio_convex (b c i : ℕ) (hi : i+2 ≤ b+2*c) :
    2*exclRatio b c (i+1) ≤ exclRatio b c i+exclRatio b c (i+2) := by
  have h₁ := exclRatio_growth b c (i+1) (by omega)
  have h₂ := (exclRatio_bounds b c i (by omega)).1
  have h₃ := (exclRatio_bounds b c (i+1) (by omega)).1
  linarith

theorem concave_nonneg_lc {x y z : ℝ} (_hx : 0 ≤ x) (_hz : 0 ≤ z)
    (hy : 0 ≤ y) (h : x+z ≤ 2*y) : x*z ≤ y^2 := by
  have h₁ := mul_le_mul h h (by linarith : 0 ≤ x+z) (by linarith : 0 ≤ 2*y)
  nlinarith only [h₁,sq_nonneg (x-z)]

theorem successful_lc (a b c : ℕ) : SeqLC (successful a b c).coeff := by
  by_cases ha : a=0
  · subst a
    intro i
    by_cases hi : i+2 ≤ b+2*c
    · let g := exclRatio b c
      let Q := (switched b c).coeff
      let S := (successful 0 b c).coeff
      have hconc := exclRatio_convex b c i hi
      have hb₀ := exclRatio_bounds b c i (by omega)
      have hb₁ := exclRatio_bounds b c (i+1) (by omega)
      have hb₂ := exclRatio_bounds b c (i+2) hi
      have hlc : (1-g i)*(1-g (i+2)) ≤ (1-g (i+1))^2 := by
        apply concave_nonneg_lc <;> dsimp [g] <;> linarith
      have hQ := switched_lc b c i
      have hQ' : (Q i:ℝ)*(Q (i+2):ℝ) ≤ (Q (i+1):ℝ)^2 := by exact_mod_cast hQ
      have hS : ∀ k ≤ b+2*c, (S k:ℝ)=(Q k:ℝ)*(1-g k) := by
        intro k hk
        have hpos : 0 < (Q k:ℝ) := by exact_mod_cast switched_positive b c k hk
        dsimp [S,Q,g,exclRatio,successful]
        simp only [if_true,coeff_sub,Int.cast_sub]
        field_simp [ne_of_gt hpos]
      have hprod := mul_le_mul hQ' hlc
        (mul_nonneg (by dsimp [g]; linarith) (by dsimp [g]; linarith) :
          0 ≤ (1-g i)*(1-g (i+2))) (sq_nonneg (Q (i+1):ℝ))
      have hfinal : (S i:ℝ)*(S (i+2):ℝ) ≤ (S (i+1):ℝ)^2 := by
        rw [hS i (by omega),hS (i+1) (by omega),hS (i+2) hi]
        nlinarith only [hprod]
      exact_mod_cast hfinal
    · have hz := switched_zero_above b c (i+2) (by omega)
      have hcorr := correction_le_switched b c (i+2)
      have hcorr' := correction_nonneg b c (i+2)
      rw [hz] at hcorr
      have hc0 : (correction b c).coeff (i+2)=0 := le_antisymm hcorr hcorr'
      simp only [successful,if_true,coeff_sub,hz,hc0,sub_zero,mul_zero]
      exact sq_nonneg _
  · simpa [successful,ha] using switched_lc b c

end ShortSpider
