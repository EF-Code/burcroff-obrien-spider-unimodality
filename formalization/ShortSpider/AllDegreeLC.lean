import ShortSpider.CentralLC

namespace ShortSpider
open Polynomial

/-- Convolution with a nonnegative linear factor preserves ordinary
unimodality without requiring full global log-concavity. -/
theorem bitConv_hasMode {f : ℕ→ℤ} {m : ℕ} (hf : HasMode f m)
    (hn : ∀ k, 0  ≤  f k) {w : ℤ} (hw : 0  ≤  w) :
    ∃ p, (p=m ∨ p=m+1) ∧ HasMode (bitConv w f) p := by
  let g := bitConv w f
  have hpre : ∀ k  <  m, g k  ≤  g (k+1) := by
    intro k hk
    cases k with
    | zero =>
      simp only [g,bitConv,shift,mul_zero,add_zero]
      exact (hf.1 0 hk).trans (le_add_of_nonneg_right (mul_nonneg hw (hn 0)))
    | succ k =>
      exact add_le_add (hf.1 (k+1) hk) (mul_le_mul_of_nonneg_left (hf.1 k (by omega)) hw)
  have hsuf : ∀ k, m+1  ≤  k → g (k+1)  ≤  g k := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      exact add_le_add (hf.2 (k+1) (by omega))
        (mul_le_mul_of_nonneg_left (hf.2 k (by omega)) hw)
  by_cases hstep : g m  ≤  g (m+1)
  · refine ⟨m+1,Or.inr rfl,?_,hsuf⟩
    intro k hk
    by_cases he : k=m
    · simpa [he] using hstep
    · exact hpre k (by omega)
  · refine ⟨m,Or.inl rfl,hpre,?_⟩
    intro k hk
    by_cases he : k=m
    · simpa [he] using le_of_not_ge hstep
    · exact hsuf k (by omega)

theorem unimodal_mul_pow_bit {P : Polynomial ℤ} {p : ℕ} (h : HasMode P.coeff p)
    (hn : ∀ k, 0  ≤  P.coeff k) {w : ℤ} (hw : 0  ≤  w) (b : ℕ) :
    ∃ p', HasMode (P*(1+C w*X)^b).coeff p' := by
  induction b with
  | zero => exact ⟨p,by simpa using h⟩
  | succ b ih =>
    obtain ⟨q,hq⟩ := ih
    have hnon := coeffNonneg_mul hn (coeffNonneg_pow (P:=1+C w*X)
      (fun i => by
        have hh := bitConv_nonneg hw noHoles_one.1 i
        rw [← bitConv_coeff] at hh
        simpa using hh) b)
    obtain ⟨p',_,hp'⟩ := bitConv_hasMode hq hnon hw
    refine ⟨p',?_⟩
    rw [pow_succ,← mul_assoc,bitConv_coeff]
    exact hp'

theorem uncorrected_factor (a b c : ℕ) :
    uncorrected a b c = uncorrected a 0 c*high^b := by
  unfold uncorrected reference switched
  rw [zero_add,pow_zero,one_mul,pow_add]
  ring

theorem uncorrected_nonneg (a b c : ℕ) : ∀ i, 0 ≤ (uncorrected a b c).coeff i := by
  intro i
  unfold uncorrected
  rw [coeff_add]
  exact add_nonneg ((reference_rankBounds a b c).1 i)
    (coeffNonneg_mul X_nonneg (switched_nonneg b c) i)

theorem uncorrected_unimodal_from_base (a b c : ℕ)
    (h : ∃ p, HasMode (uncorrected a 0 c).coeff p) :
    ∃ p, HasMode (uncorrected a b c).coeff p := by
  obtain ⟨p,hp⟩ := h
  have hh := unimodal_mul_pow_bit hp (uncorrected_nonneg a 0 c) (w:=2) (by norm_num) b
  rwa [uncorrected_factor,high,show (2:Polynomial ℤ)=C 2 by norm_num]

theorem uncorrected_unimodal_large (a b c : ℕ) (hs : 539 ≤ a+c) :
    ∃ p, HasMode (uncorrected a b c).coeff p :=
  uncorrected_unimodal_from_base a b c (uncorrected_unimodal_large_small_b a 0 c hs (by omega))

theorem uncorrected_suffix (a b c k : ℕ) (hk : 2*(a+b+2*c) ≤ 3*k+1) :
    (uncorrected a b c).coeff (k+2) ≤ (uncorrected a b c).coeff (k+1) := by
  have hP := reference_suffix (reference_rankBounds a b c) (k+1) (by omega)
  have hP' := reference_suffix (reference_rankBounds a b c) k hk
  have hQ := switched_lr_reference a b c k (k+1) (by omega)
  have hQ' : (switched b c).coeff (k+1) ≤ (switched b c).coeff k := by
    by_cases hpos : k ≤ a+b+2*c
    · exact le_of_mul_le_mul_right (hQ.trans (mul_le_mul_of_nonneg_left hP' (switched_nonneg b c k)))
        (reference_positive a b c k hpos)
    · have hz := rankBounds_zero_above (reference_rankBounds a b c) (i:=k+1) (by omega)
      have hle := switched_le_reference a b c (k+1)
      rw [hz] at hle
      exact hle.trans (switched_nonneg b c k)
  unfold uncorrected
  rw [coeff_add,coeff_add,mul_comm X,coeff_mul_X,coeff_mul_X]
  exact add_le_add hP hQ'

theorem actual_eq_uncorrected (a b c : ℕ) (ha : a≠0) :
    omissionPoly a b c=uncorrected a b c := by
  simp [omissionPoly_eq_reference,uncorrected,successful,ha]

theorem correction_agrees_prefix (b c i : ℕ) (hi : i ≤ (2*(b+2*c)+1)/3+1)
    (hb : c+3 ≤ b) :
    (omissionPoly 0 b c).coeff i = (uncorrected 0 b c).coeff i := by
  have hip : i ≤ b+c := by omega
  cases i with
  | zero => simp [omission_coeff_zero,uncorrected]
  | succ i =>
    rw [omission_coeff_succ]
    unfold uncorrected
    rw [coeff_add,mul_comm X,coeff_mul_X]
    simp [successful,correction_coeff,show ¬ (b+c ≤ i) by omega]

theorem actual_unimodal_from_uncorrected (b c : ℕ) (hb : c+3 ≤ b)
    (h : ∃ p, HasMode (uncorrected 0 b c).coeff p) :
    ∃ p, HasMode (omissionPoly 0 b c).coeff p := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := firstMode_exists hp
  have hqm := firstMode_hasMode hp hq
  let U := (2*(b+2*c)+1)/3+1
  have hsuf : ∀ i, U ≤ i → (uncorrected 0 b c).coeff (i+1) ≤ (uncorrected 0 b c).coeff i := by
    intro i hi
    have hidx : i-1+1=i := by dsimp [U] at hi; omega
    have hh := uncorrected_suffix 0 b c (i-1) (by dsimp [U] at hi; omega)
    simpa [hidx,show i-1+2=i+1 by omega] using hh
  have hqU : q ≤ U := by
    by_contra hn
    exact (not_lt_of_ge (decreasingChain hsuf le_rfl (by omega))) (hq.2 U (by omega))
  refine ⟨q,?_,?_⟩
  · intro i hi
    rw [correction_agrees_prefix b c i (by dsimp [U] at hqU; omega) hb,
      correction_agrees_prefix b c (i+1) (by dsimp [U] at hqU; omega) hb]
    exact hqm.1 i hi
  · intro i hi
    by_cases hU : U ≤ i
    · have hidx : i-1+1=i := by dsimp [U] at hU; omega
      have hh := omission_suffix 0 b c (i-1) (by dsimp [U] at hU; omega)
      simpa [hidx,show i-1+2=i+1 by omega] using hh
    · rw [correction_agrees_prefix b c (i+1) (by dsimp [U] at hU; omega) hb,
        correction_agrees_prefix b c i (by dsimp [U] at hU; omega) hb]
      exact hqm.2 i hi

theorem actual_unimodal_large (a b c : ℕ) (hs : 539 ≤ a+c) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  by_cases ha : a=0
  · subst a
    by_cases hb : c+3 ≤ b
    · exact actual_unimodal_from_uncorrected b c hb (uncorrected_unimodal_large 0 b c hs)
    · exact actual_unimodal_large_small_b 0 b c hs (by omega)
  · rw [actual_eq_uncorrected a b c ha]
    exact uncorrected_unimodal_large a b c hs

end ShortSpider
