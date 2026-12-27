import ShortSpider.ReferenceMargins

namespace ShortSpider
open Polynomial

theorem actual_positive (a b c i : ℕ) (hi : i  ≤  a+b+2*c) :
    0  <  (omissionPoly a b c).coeff i := by
  cases i with
  | zero => rw [omission_coeff_zero]; exact reference_positive a b c 0 (by omega)
  | succ i =>
    rw [omission_coeff_succ]
    have hp := reference_positive a b c (i+1) hi
    linarith [(successful_bounded a b c i).1]

theorem actual_firstMode_band (a b c p : ℕ) (h : FirstMode (omissionPoly a b c).coeff p) :
    (a+b+2*c)/3  ≤  p ∧ p  ≤  (2*(a+b+2*c)+1)/3+1 := by
  let m := a+b+2*c
  let U := (2*m+1)/3+1
  constructor
  · by_contra hn
    have hh := omission_strict_prefix a b c p (by omega)
    exact (not_lt_of_ge (h.1 (p+1))) hh
  · by_contra hn
    have hsuf : ∀ i, U  ≤  i → (omissionPoly a b c).coeff (i+1)  ≤  (omissionPoly a b c).coeff i := by
      intro i hi
      have hidx : i-1+1=i := by dsimp [U] at hi; omega
      have hh := omission_suffix a b c (i-1) (by dsimp [U] at hi; omega)
      simpa [hidx,show i-1+2=i+1 by omega] using hh
    have hp : U  <  p := by dsimp [U,m]; omega
    exact (not_lt_of_ge (decreasingChain hsuf le_rfl hp.le)) (h.2 U hp)

theorem candidate_band_central {m p M i : ℕ} (hm : 540  ≤  m)
    (hp₀ : m/3  ≤  p) (hp₁ : p  ≤  (2*m+1)/3+1)
    (hM₀ : m-1  ≤  M) (hM₁ : M  ≤  m+1) (hi₀ : p-3  ≤  i) (hi₁ : i  ≤  p+3) :
    8*M  ≤  25*i ∧ 25*i  ≤  17*M := by omega

theorem perturbation_budget (s S m M : ℕ)
    (hs : 540  ≤  s) (hS₀ : s-1  ≤  S) (hS₁ : S  ≤  s+1) (hm : s  ≤  m) (hM : m  ≤  M) :
    (38*(S:ℝ)+17)*Real.exp (-(S:ℝ)/36)/(M:ℝ)  ≤  
      (38*((s:ℝ)+1)+17)*Real.exp (-(((s:ℝ)-1)/36))/(m:ℝ) := by
  have hS₀' : (s:ℝ)-1  ≤  (S:ℝ) := by
    have hh : (s:ℝ)  ≤  (S:ℝ)+1 := by exact_mod_cast (show s  ≤  S+1 by omega)
    linarith
  have hS₁' : (S:ℝ)  ≤  (s:ℝ)+1 := by exact_mod_cast hS₁
  have hm' : 0  <  (m:ℝ) := by exact_mod_cast (show 0  <  m by omega)
  have hM' : (m:ℝ)  ≤  (M:ℝ) := by exact_mod_cast hM
  gcongr <;> linarith

theorem logCoeff_mono_of_pos {P : Polynomial ℤ} {i j : ℕ}
    (hp : 0  <  P.coeff i) (hle : P.coeff i  ≤  P.coeff j) :
    logCoeff P i  ≤  logCoeff P j := by
  unfold logCoeff
  apply Real.log_le_log (by exact_mod_cast hp)
  exact_mod_cast hle

theorem coeff_lt_of_logCoeff_lt {P : Polynomial ℤ} {i j : ℕ}
    (hp : 0  <  P.coeff j) (h : logCoeff P i  <  logCoeff P j) :
    P.coeff i  <  P.coeff j := by
  by_contra hn
  exact (not_lt_of_ge (logCoeff_mono_of_pos hp (le_of_not_gt hn))) h

/-- All analytic obligations for mode-step reduced to the two reference
margin comparisons. This theorem uses actual first modes and preserves
the strictness of both adjacent comparisons. -/
theorem actual_step_via_reference
    (a b c A B C p q : ℕ)
    (hs : 540  ≤  a+c) (hS₀ : a+c-1  ≤  A+C) (hS₁ : A+C  ≤  a+c+1)
    (hM₀ : a+b+2*c  ≤  A+B+2*C) (hM₁ : A+B+2*C  ≤  a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (hlower : 1/(40*((a+b+2*c:ℕ):ℝ))  ≤  
      (logCoeff (reference A B C) p-logCoeff (reference A B C) (p-1))-
      (logCoeff (reference a b c) p-logCoeff (reference a b c) (p-1)))
    (hupper : 1/(40*((a+b+2*c:ℕ):ℝ))  ≤  
      (logCoeff (reference a b c) (p+1)-logCoeff (reference a b c) p)-
      (logCoeff (reference A B C) (p+2)-logCoeff (reference A B C) (p+1))) :
    p  ≤  q ∧ q  ≤  p+1 := by
  let m := a+b+2*c
  let M := A+B+2*C
  let s := a+c
  let S := A+C
  let E := (38*((s:ℝ)+1)+17)*Real.exp (-(((s:ℝ)-1)/36))/(m:ℝ)
  have hband := actual_firstMode_band a b c p hp
  have hm : 540  ≤  m := by omega
  have hpp : 3  <  p := by omega
  have hp1 : p-1+1=p := by omega
  have hp2 : 0  <  p-1 := by omega
  have hMp : p+2  ≤  M := by omega
  have hmp : p+2  ≤  m := by omega
  have hcentral : ∀ k, p-3  ≤  k → k  ≤  p+3 → 8*m  ≤  25*k ∧ 25*k  ≤  17*m :=
    fun k h₀ h₁ => candidate_band_central hm hband.1 hband.2 (by omega) (by omega) h₀ h₁
  have hcentral' : ∀ k, p-3  ≤  k → k  ≤  p+3 → 8*M  ≤  25*k ∧ 25*k  ≤  17*M :=
    fun k h₀ h₁ => candidate_band_central hm hband.1 hband.2 (by omega) (by omega) h₀ h₁
  have hE : 2*E  <  1/(40*(m:ℝ)) := by
    dsimp [E]
    have hh := Analytic.wide_less_margin s (by omega) (m:ℝ) (by exact_mod_cast (show 0  <  m by omega))
    simpa only [mul_div_assoc,mul_assoc] using hh
  have hE' : E+E  <  1/(40*(m:ℝ)) := by linarith only [hE]
  have hbudget : ∀ i, p-1  ≤  i → i  ≤  p+1 →
      |logCorrection a b c (i+1)-logCorrection a b c i|  ≤  E := by
    intro i hi hi'
    have h := logCorrection_slope a b c i (by omega) (by omega)
      (hcentral (i-1) (by omega) (by omega)).1
      (hcentral (i+1) (by omega) (by omega)).2
    have hb := perturbation_budget s s m m (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.trans (by simpa [E,m,s] using hb)
  have hbudget' : ∀ i, p-1  ≤  i → i  ≤  p+1 →
      |logCorrection A B C (i+1)-logCorrection A B C i|  ≤  E := by
    intro i hi hi'
    have h := logCorrection_slope A B C i (by omega) (by omega)
      (hcentral' (i-1) (by omega) (by omega)).1
      (hcentral' (i+1) (by omega) (by omega)).2
    have hb := perturbation_budget s S m M (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.trans (by simpa [E,m,s,M,S] using hb)
  have h₁ := hbudget (p-1) (by omega) (by omega)
  have h₂ := hbudget' (p-1) (by omega) (by omega)
  rw [hp1] at h₁ h₂
  have h₃ := hbudget p (by omega) (by omega)
  have h₄ := hbudget' (p+1) (by omega) (by omega)
  have hlo := Analytic.margin_survives hlower h₂ h₁ hE'
  have hhi := Analytic.margin_survives hupper h₃ h₄ hE'
  have hfact : ∀ i, 0  <  i → i  ≤  m →
      logCoeff (omissionPoly a b c) i=logCoeff (reference a b c) i+logCorrection a b c i :=
    fun i hi hdeg => actual_log_factor a b c i hi hdeg
  have hfact' : ∀ i, 0  <  i → i  ≤  M →
      logCoeff (omissionPoly A B C) i=logCoeff (reference A B C) i+logCorrection A B C i :=
    fun i hi hdeg => actual_log_factor A B C i hi hdeg
  have hpre : logCoeff (omissionPoly a b c) (p-1)  ≤  logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p-1) (by omega)) (hp.1 _)
  have hpost : logCoeff (omissionPoly a b c) (p+1)  ≤  logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p+1) (by omega)) (hp.1 _)
  rw [hfact _ (by omega) (by omega),hfact _ (by omega) (by omega)] at hpre hpost
  have hleft : logCoeff (omissionPoly A B C) (p-1)  <  logCoeff (omissionPoly A B C) p := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hlo,hpre]
  have hright : logCoeff (omissionPoly A B C) (p+2)  <  logCoeff (omissionPoly A B C) (p+1) := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hhi,hpost]
  obtain ⟨q',hq'⟩ := actual_unimodal_large A B C (by omega)
  have hqm := firstMode_hasMode hq' hq
  exact strict_adjacent_mode_step (by omega) hqm
    (coeff_lt_of_logCoeff_lt (actual_positive A B C p (by omega)) hleft)
    (coeff_lt_of_logCoeff_lt (actual_positive A B C (p+1) (by omega)) hright)

theorem add_extension_step (a b c A B C p q : ℕ)
    (hs : 540 ≤ a+c) (hS₀ : a+c-1 ≤ A+C) (hS₁ : A+C ≤ a+c+1)
    (hM₀ : a+b+2*c ≤ A+B+2*C) (hM₁ : A+B+2*C ≤ a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (href : reference A B C = reference a b c*low) : p ≤ q ∧ q ≤ p+1 := by
  let m := a+b+2*c
  have hm : 540 ≤ m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hcentral : ∀ i, p-3 ≤ i → i ≤ p+3 → 8*m ≤ 25*i ∧ 25*i ≤ 17*m :=
    fun i hi hi' => candidate_band_central hm hpband.1 hpband.2 (by omega) (by omega) hi hi'
  have h₁ := add_ref_lower_margin (a+c) (b+c) (p-1) (by omega)
    (by have hh := (hcentral (p-1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral p (by omega) (by omega)).2; omega)
  have h₂ := add_ref_upper_margin (a+c) (b+c) (p+1) (by omega)
    (by have hh := (hcentral (p+1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral (p+2) (by omega) (by omega)).2; omega)
  have hw : weighted (a+c) (b+c)=reference a b c := rfl
  rw [hw,← href,show p-1+1=p by omega,show a+c+(b+c)=m by omega] at h₁
  rw [hw,← href,show p+1-1=p by omega,show a+c+(b+c)=m by omega] at h₂
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1/(40*(m:ℝ)) ≤ 1/(7*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(40*(m:ℝ)) ≤ 1/(15*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_reference a b c A B C p q hs hS₀ hS₁ hM₀ hM₁ hp hq
    (hm₁.trans h₁) (hm₂.trans h₂)

theorem large_step_add1 (a b c p q : ℕ) (hs : 540 ≤ a+c)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  apply add_extension_step a b c (a+1) b c p q hs (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show a+1+c=a+c+1 by omega,pow_succ]
  ring

theorem large_step_extend2 (a b c p q : ℕ) (hs : 540 ≤ a+c) (hb : 0 < b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  apply add_extension_step a b c a (b-1) (c+1) p q hs (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show b-1+(c+1)=b+c by omega,show a+(c+1)=a+c+1 by omega,pow_succ]
  ring

theorem large_step_extend1 (a b c p q : ℕ) (hs : 540 ≤ a+c) (ha : 0 < a)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  let m := a+b+2*c
  let M := m-1
  have hm : 540 ≤ m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hcentral : ∀ i, p-3 ≤ i → i ≤ p+3 → 8*M ≤ 25*i ∧ 25*i ≤ 17*M :=
    fun i hi hi' => candidate_band_central hm hpband.1 hpband.2 (by omega) (by omega) hi hi'
  let q₀ := a+c-1
  let p₀ := b+c
  have hdeg : q₀+p₀=M := by omega
  have h₁ := replace_ref_lower_margin q₀ p₀ (p-1) (by omega)
    (by rw [hdeg]; exact (hcentral (p-1) (by omega) (by omega)).1)
    (by rw [hdeg]; have hh := (hcentral p (by omega) (by omega)).2; omega)
  have h₂ := replace_ref_upper_margin q₀ p₀ (p+1) (by omega)
    (by rw [hdeg]; have hh := (hcentral p (by omega) (by omega)).1; omega)
    (by rw [hdeg]; exact (hcentral (p+2) (by omega) (by omega)).2)
  have hx : weighted q₀ p₀*low=reference a b c := by
    unfold weighted reference
    dsimp [q₀,p₀]
    conv_rhs => rw [show a+c=a+c-1+1 by omega,pow_succ]
    ring
  have hy : weighted q₀ p₀*high=reference (a-1) (b+1) c := by
    unfold weighted reference
    dsimp [q₀,p₀]
    rw [show a-1+c=a+c-1 by omega,show b+1+c=b+c+1 by omega,pow_succ]
    ring
  rw [hx,hy,hdeg,show p-1+1=p by omega] at h₁
  rw [hx,hy,hdeg,show p+1-1=p by omega] at h₂
  have hm' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMe : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show M ≤ m by omega)
  have hm₁ : 1/(40*(m:ℝ)) ≤ 1/(35*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(40*(m:ℝ)) ≤ 1/(24*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_reference a b c (a-1) (b+1) c p q hs
    (by omega) (by omega) (by omega) (by omega) hp hq (hm₁.trans h₁) (hm₂.trans h₂)

end ShortSpider
