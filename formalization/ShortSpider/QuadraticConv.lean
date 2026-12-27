import ShortSpider.Convolution

namespace ShortSpider

def ZLR (f g : ℤ → ℤ) : Prop :=
  ∀ i j : ℤ, i≤j → f j*g i≤f i*g j

def pad (f : ℕ → ℤ) (k : ℤ) : ℤ :=
  if 0≤k then f k.toNat else 0

theorem pad_lr {f g : ℕ → ℤ} (h : LR f g) : ZLR (pad f) (pad g) := by
  intro i j hij
  by_cases hi : 0 ≤ i
  · have hj := hi.trans hij
    simp only [pad,if_pos hi,if_pos hj]
    exact h i.toNat j.toNat (Int.toNat_le_toNat hij)
  · simp [pad,hi]

theorem lr_of_pad {f g : ℕ → ℤ} (h : ZLR (pad f) (pad g)) : LR f g := by
  intro i j hij
  simpa [pad] using h i j (by exact_mod_cast hij)

def zQuad (v w : ℤ) (f : ℤ→ℤ) (i : ℤ) : ℤ :=
  f i + v*f (i-1)+w*f (i-2)

/-- Quadratic TP2 convolution: the sole reversed-index term in an
adjacent minor is compensated by the central v² term. -/
theorem zlr_quad {f g : ℤ→ℤ} (h : ZLR f g) {v w : ℤ}
    (hv : 0≤v) (hw : 0≤w) (hLC : w≤v^2) :
    ZLR (zQuad v w f) (zQuad v w g) := by
  intro i j hij
  by_cases he : i=j
  · subst j
    exact le_rfl
  have hlt : i<j := lt_of_le_of_ne hij he
  have h00 := h i j hij
  have h01 := mul_le_mul_of_nonneg_left (h (i-1) j (by omega)) hv
  have h02 := mul_le_mul_of_nonneg_left (h (i-2) j (by omega)) hw
  have h10 := mul_le_mul_of_nonneg_left (h i (j-1) (by omega)) hv
  have h12 := mul_le_mul_of_nonneg_left (h (i-2) (j-1) (by omega)) (mul_nonneg hv hw)
  have h21 := mul_le_mul_of_nonneg_left (h (i-1) (j-2) (by omega)) (mul_nonneg hv hw)
  have h22 := mul_le_mul_of_nonneg_left (h (i-2) (j-2) (by omega)) (sq_nonneg w)
  by_cases ha : j=i+1
  · have hc := mul_le_mul_of_nonneg_left (h (i-1) (j-1) (by omega)) (sub_nonneg.mpr hLC)
    have hidx1 : j-1=i := by omega
    have hidx2 : j-2=i-1 := by omega
    simp only [hidx1,hidx2] at h01 h02 h10 h12 h21 h22 hc
    unfold zQuad
    rw [hidx1,hidx2]
    nlinarith only [h00,h01,h02,h10,h12,h21,h22,hc]
  · have h20 := mul_le_mul_of_nonneg_left (h i (j-2) (by omega)) hw
    have h11 := mul_le_mul_of_nonneg_left (h (i-1) (j-1) (by omega)) (sq_nonneg v)
    unfold zQuad
    nlinarith only [h00,h01,h02,h10,h12,h21,h22,h20,h11]

def quadConv (v w : ℤ) (f : ℕ→ℤ) (i : ℕ) : ℤ :=
  f i + v*shift f i+w*shift (shift f) i

theorem pad_quad (v w : ℤ) (f : ℕ→ℤ) : zQuad v w (pad f)=pad (quadConv v w f) := by
  funext i
  by_cases hi : 0 ≤ i
  · have he : i=↑i.toNat := (Int.toNat_of_nonneg hi).symm
    rw [he]
    cases h : i.toNat with
    | zero => norm_num [zQuad,pad,quadConv,shift]
    | succ k =>
      cases k with
      | zero => norm_num [zQuad,pad,quadConv,shift]
      | succ k =>
        simp only [zQuad,pad,quadConv,shift,Int.natCast_nonneg,if_pos,Int.toNat_natCast]
        have h₁ : (0:ℤ)≤↑(k+1+1:ℕ)-1 := by omega
        have h₂ : (0:ℤ)≤↑(k+1+1:ℕ)-2 := by omega
        simp only [h₁,h₂,if_true]
        have ht₁ : (↑(k+1+1:ℕ)-1 : ℤ).toNat=k+1 := by omega
        have ht₂ : (↑(k+1+1:ℕ)-2 : ℤ).toNat=k := by omega
        rw [ht₁,ht₂]
  · have h₁ : ¬ (0 ≤ i-1) := by omega
    have h₂ : ¬ (0 ≤ i-2) := by omega
    simp only [zQuad,pad,hi,h₁,h₂,if_false,mul_zero,add_zero]

theorem lr_quadConv {f g : ℕ→ℤ} (h : LR f g) {v w : ℤ}
    (hv : 0≤v) (hw : 0≤w) (hLC : w≤v^2) :
    LR (quadConv v w f) (quadConv v w g) := by
  have hh := zlr_quad (pad_lr h) hv hw hLC
  rw [pad_quad,pad_quad] at hh
  exact lr_of_pad hh

open Polynomial

theorem quadConv_coeff (P : Polynomial ℤ) (v w : ℤ) :
    (P*(1+C v*X+C w*X^2)).coeff = quadConv v w P.coeff := by
  have he : P*(1+C v*X+C w*X^2)=P+C v*(P*X)+C w*((P*X)*X) := by ring
  rw [he]
  funext k
  simp [quadConv,coeff_add,coeff_C_mul,coeff_shift]

theorem lr_mul_pow_quad {P Q : Polynomial ℤ} (h : LR P.coeff Q.coeff)
    {v w : ℤ} (hv : 0≤v) (hw : 0≤w) (hLC : w≤v^2) (n : ℕ) :
    LR (P*(1+C v*X+C w*X^2)^n).coeff (Q*(1+C v*X+C w*X^2)^n).coeff := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc,quadConv_coeff,quadConv_coeff]
    exact lr_quadConv ih hv hw hLC

theorem quadConv_shift (v w : ℤ) (f : ℕ→ℤ) :
    quadConv v w (shift f) = shift (quadConv v w f) := by
  funext k
  cases k with
  | zero => simp [quadConv,shift]
  | succ k => rfl

theorem lc_mul_pow_quad {P : Polynomial ℤ}
    (h : LR P.coeff (shift P.coeff))
    {v w : ℤ} (hv : 0≤v) (hw : 0≤w) (hLC : w≤v^2) (n : ℕ) :
    LR (P*(1+C v*X+C w*X^2)^n).coeff
      (shift (P*(1+C v*X+C w*X^2)^n).coeff) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,quadConv_coeff,← quadConv_shift]
    exact lr_quadConv ih hv hw hLC

/-- A finite nonnegative sequence has no holes when its zero
coefficients imply all subsequent coefficients vanish. -/
def NoHoles (f : ℕ→ℤ) : Prop :=
  (∀ i, 0≤f i) ∧ 0<f 0 ∧ (∀ i j, i≤j → f i=0 → f j=0)

theorem lr_trans_noHoles {f g h : ℕ→ℤ} (hfg : LR f g) (hgh : LR g h)
    (hg : NoHoles g) (hf : ∀ i, 0≤f i) (hh : ∀ i, 0≤h i) : LR f h := by
  intro i j hij
  by_cases hi : 0<g i
  · have h₁ := mul_le_mul_of_nonneg_right (hfg i j hij) (hh i)
    have h₂ := mul_le_mul_of_nonneg_left (hgh i j hij) (hf i)
    apply le_of_mul_le_mul_left _ hi
    nlinarith only [h₁,h₂]
  · have hg0 : g i=0 := le_antisymm (le_of_not_gt hi) (hg.1 i)
    have hgj := hg.2.2 i j hij hg0
    have ht := hfg 0 j (Nat.zero_le _)
    rw [hgj,mul_zero] at ht
    have hfz : f j=0 := le_antisymm (nonpos_of_mul_nonpos_left ht hg.2.1) (hf j)
    rw [hfz,zero_mul]
    exact mul_nonneg (hf i) (hh j)

theorem noHoles_one : NoHoles (1 : Polynomial ℤ).coeff := by
  constructor
  · intro i
    simp [coeff_one]
    split <;> norm_num
  · constructor
    · simp
    · intro i j hij hz
      simp only [coeff_one] at hz ⊢
      by_cases hi : i=0
      · simp [hi] at hz
      · have hj : j≠0 := by omega
        simp [hj]

theorem noHoles_bit {f : ℕ→ℤ} (h : NoHoles f) {v : ℤ}
    (hv : 0<v) : NoHoles (bitConv v f) := by
  refine ⟨bitConv_nonneg hv.le h.1,?_,?_⟩
  · simpa [bitConv,shift] using h.2.1
  · intro i j hij hz
    cases i with
    | zero => simp [bitConv,shift] at hz; linarith [h.2.1]
    | succ i =>
      have hi : f (i+1)=0 := by
        simp only [bitConv,shift] at hz
        linarith [h.1 (i+1),mul_nonneg hv.le (h.1 i)]
      have hi' : f i=0 := by
        simp only [bitConv,shift,hi,zero_add] at hz
        exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hv)
      cases j with
      | zero => omega
      | succ j =>
        have hj := h.2.2 i j (by omega) hi'
        have hj' := h.2.2 (i+1) (j+1) hij hi
        simp [bitConv,shift,hj,hj']

theorem quadConv_nonneg {f : ℕ→ℤ} (hf : ∀ i, 0≤f i) {v w : ℤ}
    (hv : 0≤v) (hw : 0≤w) : ∀ i, 0≤quadConv v w f i := by
  rintro (_ | _ | k)
  · simpa [quadConv,shift] using hf 0
  · simpa [quadConv,shift] using add_nonneg (hf 1) (mul_nonneg hv (hf 0))
  · exact add_nonneg (add_nonneg (hf _) (mul_nonneg hv (hf _))) (mul_nonneg hw (hf _))

theorem noHoles_quad {f : ℕ→ℤ} (h : NoHoles f) {v w : ℤ}
    (hv : 0<v) (hw : 0<w) : NoHoles (quadConv v w f) := by
  refine ⟨quadConv_nonneg h.1 hv.le hw.le,?_,?_⟩
  · simpa [quadConv,shift] using h.2.1
  · intro i j hij hz
    cases i with
    | zero => simp [quadConv,shift] at hz; linarith [h.2.1]
    | succ i =>
      cases i with
      | zero =>
        simp only [quadConv,shift,mul_zero,add_zero] at hz
        have hp := mul_pos hv h.2.1
        linarith [h.1 1]
      | succ i =>
        simp only [quadConv,shift] at hz
        have hi : f i=0 := by
          have hh : w*f i=0 := by
            linarith [h.1 (i+1+1),mul_nonneg hv.le (h.1 (i+1)),mul_nonneg hw.le (h.1 i)]
          exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hw)
        cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero => omega
          | succ j =>
            have hj := h.2.2 i j (by omega) hi
            have hj1 := h.2.2 i (j+1) (by omega) hi
            have hj2 := h.2.2 i (j+1+1) (by omega) hi
            simp [quadConv,shift,hj,hj1,hj2]

theorem noHoles_mul_pow_bit {P : Polynomial ℤ} (h : NoHoles P.coeff)
    {v : ℤ} (hv : 0<v) (n : ℕ) : NoHoles (P*(1+C v*X)^n).coeff := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,bitConv_coeff]
    exact noHoles_bit ih hv

theorem noHoles_mul_pow_quad {P : Polynomial ℤ} (h : NoHoles P.coeff)
    {v w : ℤ} (hv : 0<v) (hw : 0<w) (n : ℕ) :
    NoHoles (P*(1+C v*X+C w*X^2)^n).coeff := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,quadConv_coeff]
    exact noHoles_quad ih hv hw

end ShortSpider
