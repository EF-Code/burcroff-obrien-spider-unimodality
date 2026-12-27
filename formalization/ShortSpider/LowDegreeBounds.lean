import ShortSpider.LowDegreeSuppression
namespace ShortSpider
open Polynomial
namespace Analytic
theorem inverse_ratio_difference_wide_lowDegree {m i D E : ℝ}
    (hm : 0<m) (hi0 : 0 ≤ i) (hi1 : i ≤ 75*m/100)
    (hD : 25*m/100≤D) (hE : 25*m/100≤E)
    (hgap1 : 1≤D-E) (hgap2 : D-E≤2) (hEupper : E≤2*m) :
    1/(2*m) ≤ (i+1)/E - i/D ∧ (i+1)/E - i/D ≤ 28/m := by
  have hDp : 0<D := by linarith
  have hEp : 0<E := by linarith
  have heq : (i+1)/E-i/D = 1/E + i*(D-E)/(E*D) := by
    field_simp
    ring
  have hneg : 0 ≤ i*(D-E)/(E*D) := div_nonneg (mul_nonneg hi0 (by linarith)) (mul_nonneg hEp.le hDp.le)
  rw [heq]
  constructor
  · have hh : 1/(2*m) ≤ 1/E := by
      apply one_div_le_one_div_of_le hEp hEupper
    linarith
  · have hu : 1/E≤4/m := by
      apply (div_le_div_iff₀ hEp hm).2
      linarith
    have hnum : i*(D-E) ≤ 2*(75*m/100) := by nlinarith
    have hden : (25*m/100)^2 ≤ E*D := by nlinarith
    have hfrac : i*(D-E)/(E*D) ≤ 24/m := by
      apply (div_le_div_iff₀ (by positivity) hm).2
      have h₁ : i*(D-E)*m ≤ (3/2)*m^2 := by nlinarith
      have h₂ : (3/2)*m^2 ≤ 24*(E*D) := by nlinarith
      linarith
    have hconst : 4/m+24/m≤28/m := by
      rw [← add_div]
      gcongr
      norm_num
    linarith

end Analytic

theorem invRank_curvature_wide_lowDegree (q p i : ℕ)
    (hi : 0 < i) (hlo : 8*(q+p) ≤ 20*i) (hhi : 4*(i+1) ≤ 3*(q+p)) :
    1/(2*((q+p:ℕ):ℝ)) ≤ invRankRatio q p (i+1)-invRankRatio q p i ∧
      invRankRatio q p (i+1)-invRankRatio q p i ≤ 28/((q+p:ℕ):ℝ) := by
  have hdeg : i+1 ≤ q+p := by omega
  have hM : 0 < ((q+p:ℕ):ℝ) := by exact_mod_cast (show 0 < q+p by omega)
  have hIhi : (i:ℝ) ≤ 75*((q+p:ℕ):ℝ)/100 := by
    have hh : 4*((i:ℝ)+1) ≤ 3*((q+p:ℕ):ℝ) := by exact_mod_cast hhi
    linarith
  have hE := vacancy_bounds q p i (by omega)
  have hD := vacancy_bounds q p (i-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ i)] at hD
  have hgap := vacancy_drop q p (i-1) (by omega)
  rw [show i-1+1=i by omega] at hgap
  rw [invRank_identity q p (i+1) (by omega) hdeg,
    invRank_identity q p i hi (by omega),show i+1-1=i by omega]
  push_cast
  apply Analytic.inverse_ratio_difference_wide_lowDegree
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


theorem invRank_central_upper_wide_lowDegree (q p i : ℕ) (hi : 0 < i)
    (hhi : 4*i ≤ 3*(q+p)) :
    invRankRatio q p i ≤ 3 := by
  have hdeg : i ≤ q+p := by omega
  have hp : 0 < ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hdeg
  have h := (weighted_rankBounds q p).2 (i-1)
  rw [show i-1+1=i by omega] at h
  have h' : ((q:ℝ)+p-(↑(i-1):ℝ))*((weighted q p).coeff (i-1):ℝ) ≤ 
    ((↑(i-1):ℝ)+1)*((weighted q p).coeff i:ℝ) := by exact_mod_cast h.1
  rw [Nat.cast_sub (by omega : 1 ≤ i)] at h'
  norm_num at h'
  have hhi' : 4*(i:ℝ) ≤ 3*((q:ℝ)+p) := by exact_mod_cast hhi
  have hmarg : 1*(i:ℝ) ≤ 3*((q:ℝ)+p-i+1) := by linarith
  have hc : 0 < ((q:ℝ)+p-i+1) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hmarg hp.le
  have h₂ := mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 1)
  unfold invRankRatio
  apply (div_le_iff₀ hp).2
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [h₁,h₂]


theorem correctionRatio_slope_half_wide_lowDegree (b c i : ℕ) (hi : i+1  ≤  b+2*c)
    (hcentral : 4*(i+1)  ≤  3*(b+2*c)) :
    correctionRatio 0 b c (i+1)-correctionRatio 0 b c i  ≤  
      4*(c:ℝ)/((b:ℝ)+2*c)*halfAmplitude_lowDegree 0 c := by
  have hnon : 0  ≤  correctionRatio 0 b c i := by
    unfold correctionRatio
    exact div_nonneg (by exact_mod_cast correction_nonneg b c i)
      (by exact_mod_cast (reference_rankBounds 0 b c).1 i)
  by_cases he : b+c  ≤  i+1
  · have hm : (0:ℝ)  <  (b:ℝ)+2*c := by
      exact_mod_cast (show 0  <  b+2*c by omega)
    have hC : (b:ℝ)+2*c  ≤  4*(c:ℝ) := by
      exact_mod_cast (show b+2*c  ≤  4*c by omega)
    have hscale : 1  ≤  4*(c:ℝ)/((b:ℝ)+2*c) := (le_div_iff₀ hm).2 (by simpa using hC)
    have hmul := mul_le_mul_of_nonneg_right hscale (halfAmplitude_nonneg_lowDegree 0 c)
    have hsmall := correctionRatio_small_half_lowDegree b c (i+1) hi
    linarith
  · have hz : (correction b c).coeff (i+1)=0 := by simp [correction_coeff,he]
    simp only [correctionRatio,hz,Int.cast_zero,zero_div,zero_sub]
    exact (neg_nonpos.mpr hnon).trans (by unfold halfAmplitude_lowDegree; positivity)



theorem successfulRatio_slope_half_wide_lowDegree (a b c i : ℕ)
    (hm : 60  ≤  a+b+2*c) (hlo : 9*(a+b+2*c)  ≤  20*i)
    (hhi : 4*(i+1)  ≤  3*(a+b+2*c)) :
    0  ≤  successfulRatio a b c i-successfulRatio a b c (i+1) ∧
      successfulRatio a b c i-successfulRatio a b c (i+1)  ≤  
        20*((a:ℝ)+c)/((a:ℝ)+b+2*c)*halfAmplitude_lowDegree a c := by
  have hdeg : i+1  ≤  a+b+2*c := by omega
  have hpos : 0  <  ((reference a b c).coeff i:ℝ) := by exact_mod_cast reference_positive a b c i (by omega)
  have hpos' : 0  <  ((reference a b c).coeff (i+1):ℝ) := by exact_mod_cast reference_positive a b c (i+1) hdeg
  have hM : 0  <  ((a:ℝ)+b+2*c) := by exact_mod_cast (show 0  <  a+b+2*c by omega)
  have hI : (i:ℝ)  ≤  3*((a:ℝ)+b+2*c)/4 := by
    have hhi' : 4*((i:ℝ)+1)  ≤  3*((a:ℝ)+b+2*c) := by exact_mod_cast hhi
    linarith
  have hMv : 0  <  ((a:ℝ)+b+2*c-i) := by linarith
  have hS := successful_lr_reference a b c i (i+1) (by omega)
  have hS' : ((successful a b c).coeff (i+1):ℝ)*((reference a b c).coeff i:ℝ)  ≤  
    ((successful a b c).coeff i:ℝ)*((reference a b c).coeff (i+1):ℝ) := by exact_mod_cast hS
  have hmono : successfulRatio a b c (i+1)  ≤  successfulRatio a b c i :=
    (div_le_div_iff₀ hpos' hpos).2 hS'
  refine ⟨sub_nonneg.mpr hmono,?_⟩
  have hQsmall : switchedRatio a b c i  ≤  halfAmplitude_lowDegree a c := by
    unfold switchedRatio
    exact (div_le_iff₀ hpos).2 (switched_suppression_half_lowDegree a b c i hm hlo)
  have hQsmall' : 0  ≤  switchedRatio a b c i := by
    unfold switchedRatio
    exact div_nonneg (by exact_mod_cast switched_nonneg b c i) hpos.le
  have hQ := switchedRatio_slope a b c i (by omega)
  have hcoeff : 2*((a:ℝ)+2*c)/((a:ℝ)+b+2*c-i)   ≤  
      (16*((a:ℝ)+c))/((a:ℝ)+b+2*c) := by
    apply (div_le_div_iff₀ hMv hM).2
    have h₁ := mul_le_mul_of_nonneg_left (show (1/4:ℝ)*((a:ℝ)+b+2*c)  ≤  (a:ℝ)+b+2*c-i by linarith)
      (show 0  ≤  16*((a:ℝ)+c) by positivity)
    have h₂ := mul_nonneg (show 0  ≤  (a:ℝ) by positivity) hM.le
    have h₃ := mul_nonneg (show 0  ≤  (c:ℝ) by positivity) hM.le
    nlinarith only [h₁,h₂,h₃]
  have hQ' := (hQ.trans (mul_le_mul_of_nonneg_right hcoeff hQsmall')).trans
    (mul_le_mul_of_nonneg_left hQsmall (by positivity))
  by_cases ha : a=0
  · subst a
    have hC := correctionRatio_slope_half_wide_lowDegree b c i (by omega) (by omega)
    have hEq : ∀ j, successfulRatio 0 b c j=switchedRatio 0 b c j-correctionRatio 0 b c j := by
      intro j
      simp [successfulRatio,successful,switchedRatio,correctionRatio,sub_div]
    rw [hEq,hEq]
    push_cast at hQ' ⊢
    simp only [Nat.cast_zero,zero_add] at hQ' ⊢
    simp only [div_eq_mul_inv] at hQ' hC ⊢
    nlinarith only [hQ',hC]
  · have hEq : ∀ j, successfulRatio a b c j=switchedRatio a b c j := by
      intro j
      simp [successfulRatio,successful,switchedRatio,ha]
    rw [hEq,hEq]
    exact hQ'.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [show 0  ≤  (a:ℝ)+c by positivity] : 16*((a:ℝ)+c)  ≤  20*((a:ℝ)+c)) hM.le)
      (halfAmplitude_nonneg_lowDegree a c))



namespace Analytic
theorem perturbation_half_wide_lowDegree {m s E t₁ t₂ H₁ H₂ : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (htmax : t₂ ≤ 3)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hHmax : H₁ ≤ E)
    (hdt : |t₂-t₁| ≤ 28/m) (hdH : |H₂-H₁| ≤ 20*s*E/m) :
    |Real.log (1+t₂*H₂)-Real.log (1+t₁*H₁)| ≤ (60*s+28)*E/m := by
  have hlog := log_lipschitz_one
    (show 1 ≤ 1+t₂*H₂ by nlinarith [mul_nonneg ht₂ hH₂]) (show 1 ≤ 1+t₁*H₁ by nlinarith [mul_nonneg ht₁ hH₁])
  calc
    _  ≤  |(1+t₂*H₂)-(1+t₁*H₁)| := hlog
    _ = |t₂*(H₂-H₁)+(t₂-t₁)*H₁| := by congr 1 <;> ring
    _  ≤  |t₂*(H₂-H₁)| + |(t₂-t₁)*H₁| := abs_add_le _ _
    _ = t₂ * |H₂-H₁| + |t₂-t₁| * H₁ := by rw [abs_mul,abs_mul,abs_of_nonneg ht₂,abs_of_nonneg hH₁]
    _  ≤  (3)*(20*s*E/m)+(28/m)*E := by gcongr
    _ = ((3)*(20*s*E)+28*E)/m := by ring
    _  ≤  (60*s+28)*E/m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith [mul_nonneg hs hE]

end Analytic

theorem logCorrection_slope_half_wide_lowDegree (a b c i : ℕ) (hm : 60  ≤  a+b+2*c)
    (hi : 0  <  i) (hlo : 9*(a+b+2*c)  ≤  20*(i-1)) (hhi : 4*(i+1)  ≤  3*(a+b+2*c)) :
    |logCorrection a b c (i+1)-logCorrection a b c i|  ≤  
      (60*((a:ℝ)+c)+28)*halfAmplitude_lowDegree a c/((a:ℝ)+b+2*c) := by
  let m := a+b+2*c
  have hm' : 0  <  (m:ℝ) := by exact_mod_cast (show 0  <  m by omega)
  have hdt := invRank_curvature_wide_lowDegree (a+c) (b+c) i hi (by omega) (by omega)
  have hdt' : |invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i|  ≤  28/(m:ℝ) := by
    have hpos : 0  ≤  invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i := by
      apply le_trans _ hdt.1
      positivity
    rw [abs_of_nonneg hpos]
    simpa [show a+c+(b+c)=m by omega] using hdt.2
  have hH := successfulRatio_slope_half_wide_lowDegree a b c (i-1) hm hlo (by omega)
  have hb₀ := successfulRatio_bounds_half_lowDegree a b c (i-1) (by omega) hm hlo
  have hb₁ := successfulRatio_bounds_half_lowDegree a b c i (by omega) hm (by omega)
  rw [show i-1+1=i by omega] at hH
  have hdH : |successfulRatio a b c i-successfulRatio a b c (i-1)|  ≤  
      20*((a:ℝ)+c)*halfAmplitude_lowDegree a c/(m:ℝ) := by
    rw [abs_sub_comm,abs_of_nonneg hH.1]
    simpa [m,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hH.2
  unfold logCorrection
  rw [show i+1-1=i by omega]
  have hh := Analytic.perturbation_half_wide_lowDegree (m:=(m:ℝ)) (s:=(a:ℝ)+c)
    (E:=halfAmplitude_lowDegree a c)
    hm' (by positivity) (halfAmplitude_nonneg_lowDegree a c)
    (invRank_nonneg _ _ _) (invRank_nonneg _ _ _)
    (invRank_central_upper_wide_lowDegree _ _ _ (by omega) (by omega))
    hb₀.1 hb₁.1 hb₀.2 hdt' hdH
  simpa [m] using hh

end ShortSpider
