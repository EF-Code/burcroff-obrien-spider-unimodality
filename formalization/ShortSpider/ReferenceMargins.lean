import ShortSpider.LogPerturbation

namespace ShortSpider
open Polynomial
open Real

noncomputable def logCoeff (P : Polynomial ℤ) (i : ℕ) : ℝ := Real.log (P.coeff i:ℝ)

theorem invRank_pos (q p i : ℕ) (hi : 0 < i) (hdeg : i ≤ q+p) :
    0 < invRankRatio q p i := by
  unfold invRankRatio
  exact div_pos (by exact_mod_cast weighted_positive q p (i-1) (by omega))
    (by exact_mod_cast weighted_positive q p i hdeg)

theorem log_weight_factor (q p i : ℕ) (w : ℤ) (hw : 0 ≤ w)
    (hi : 0 < i) (hdeg : i ≤ q+p) :
    logCoeff (weighted q p*(1+C w*X)) i =
      logCoeff (weighted q p) i + Real.log (1+(w:ℝ)*invRankRatio q p i) := by
  have hp : 0 < ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hdeg
  have ht : 0 ≤ invRankRatio q p i := invRank_nonneg q p i
  have hcoef := coeff_mul_bit_succ (weighted q p) w (i-1)
  rw [show i-1+1=i by omega] at hcoef
  unfold logCoeff
  rw [hcoef]
  push_cast
  have he : ((weighted q p).coeff i:ℝ)+(w:ℝ)*((weighted q p).coeff (i-1):ℝ) =
    ((weighted q p).coeff i:ℝ)*(1+(w:ℝ)*invRankRatio q p i) := by
    unfold invRankRatio
    field_simp
  rw [he,Real.log_mul (ne_of_gt hp)]
  have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  positivity

theorem log_prev_ratio (q p i : ℕ) (hi : 0 < i) (hdeg : i ≤ q+p) :
    logCoeff (weighted q p) (i-1)-logCoeff (weighted q p) i =
      Real.log (invRankRatio q p i) := by
  unfold logCoeff invRankRatio
  rw [Real.log_div]
  · exact ne_of_gt (by exact_mod_cast weighted_positive q p (i-1) (by omega) : (0:ℝ) < ((weighted q p).coeff (i-1):ℝ))
  · exact ne_of_gt (by exact_mod_cast weighted_positive q p i hdeg : (0:ℝ) < ((weighted q p).coeff i:ℝ))

theorem add_ref_lower_margin (q p i : ℕ) (hi : 0 < i)
    (hlo : 8*(q+p) ≤ 25*i) (hhi : 25*(i+1) ≤ 17*(q+p)) :
    1/(7*((q+p:ℕ):ℝ)) ≤ 
      (logCoeff (weighted q p*low) (i+1)-logCoeff (weighted q p*low) i)-
      (logCoeff (weighted q p) (i+1)-logCoeff (weighted q p) i) := by
  have hh := Analytic.adding_bit_lower ((q+p:ℕ):ℝ)
    (invRankRatio q p i) (invRankRatio q p (i+1))
    (by exact_mod_cast (show 0 < q+p by omega))
    (invRank_pos q p i hi (by omega))
    (invRank_central_upper q p (i+1) (by omega) hhi)
    (invRank_curvature q p i hi hlo hhi).1
  have h₀ := log_weight_factor q p i 1 (by norm_num) hi (by omega)
  have h₁ := log_weight_factor q p (i+1) 1 (by norm_num) (by omega) (by omega)
  simp only [C_1,one_mul,Int.cast_one] at h₀ h₁
  change logCoeff (weighted q p*low) i = _ at h₀
  change logCoeff (weighted q p*low) (i+1) = _ at h₁
  rw [h₀,h₁]
  linarith only [hh]

theorem add_ref_upper_margin (q p i : ℕ) (hi : 0 < i)
    (hlo : 8*(q+p) ≤ 25*i) (hhi : 25*(i+1) ≤ 17*(q+p)) :
    1/(15*((q+p:ℕ):ℝ)) ≤ 
      (logCoeff (weighted q p) i-logCoeff (weighted q p) (i-1))-
      (logCoeff (weighted q p*low) (i+1)-logCoeff (weighted q p*low) i) := by
  have hh := Analytic.adding_bit_upper ((q+p:ℕ):ℝ)
    (invRankRatio q p i) (invRankRatio q p (i+1))
    (by exact_mod_cast (show 0 < q+p by omega))
    (invRank_pos q p i hi (by omega))
    (invRank_central_upper q p (i+1) (by omega) hhi)
    (invRank_curvature q p i hi hlo hhi).1
  have h₀ := log_weight_factor q p i 1 (by norm_num) hi (by omega)
  have h₁ := log_weight_factor q p (i+1) 1 (by norm_num) (by omega) (by omega)
  simp only [C_1,one_mul,Int.cast_one] at h₀ h₁
  change logCoeff (weighted q p*low) i = _ at h₀
  change logCoeff (weighted q p*low) (i+1) = _ at h₁
  have ht₀ := log_prev_ratio q p i hi (by omega)
  have ht₁ := log_prev_ratio q p (i+1) (by omega) (by omega)
  rw [show i+1-1=i by omega] at ht₁
  rw [Real.log_div,Real.log_div] at hh
  · rw [h₀,h₁]
    linarith only [hh,ht₀,ht₁]
  all_goals
    have hp₀ := invRank_pos q p i hi (by omega)
    have hp₁ := invRank_pos q p (i+1) (by omega) (by omega)
    positivity

theorem replace_ref_lower_margin (q p i : ℕ) (hi : 0 < i)
    (hlo : 8*(q+p) ≤ 25*i) (hhi : 25*(i+1) ≤ 17*(q+p)) :
    1/(35*((q+p:ℕ):ℝ)) ≤ 
      (logCoeff (weighted q p*high) (i+1)-logCoeff (weighted q p*high) i)-
      (logCoeff (weighted q p*low) (i+1)-logCoeff (weighted q p*low) i) := by
  have hh := Analytic.replacing_bit_lower ((q+p:ℕ):ℝ)
    (invRankRatio q p i) (invRankRatio q p (i+1))
    (by exact_mod_cast (show 0 < q+p by omega))
    (invRank_pos q p i hi (by omega))
    (invRank_central_upper q p (i+1) (by omega) hhi)
    (invRank_curvature q p i hi hlo hhi).1
  have hl₀ := log_weight_factor q p i 1 (by norm_num) hi (by omega)
  have hl₁ := log_weight_factor q p (i+1) 1 (by norm_num) (by omega) (by omega)
  have hh₀ := log_weight_factor q p i 2 (by norm_num) hi (by omega)
  have hh₁ := log_weight_factor q p (i+1) 2 (by norm_num) (by omega) (by omega)
  simp only [C_1,one_mul,Int.cast_one] at hl₀ hl₁
  change logCoeff (weighted q p*low) i = _ at hl₀
  change logCoeff (weighted q p*low) (i+1) = _ at hl₁
  norm_num at hh₀ hh₁
  change logCoeff (weighted q p*high) i = _ at hh₀
  change logCoeff (weighted q p*high) (i+1) = _ at hh₁
  rw [Real.log_div,Real.log_div] at hh
  · rw [hl₀,hl₁,hh₀,hh₁]
    linarith only [hh]
  all_goals
    have hp₀ := invRank_pos q p i hi (by omega)
    have hp₁ := invRank_pos q p (i+1) (by omega) (by omega)
    positivity

/-- Replacing a bit also has the upper shifted margin. The ratio
factorizes as t/(1+2t) times (1+t_prev), both increasing. -/
theorem replace_t_upper (m t₁ t₂ : ℝ) (hm : 0 < m) (ht : 0 < t₁)
    (hmax : t₂ ≤ 11/5) (hgap : 1/(2*m) ≤ t₂-t₁) :
    1/(24*m) ≤ Real.log (t₂/(1+2*t₂))-Real.log (t₁/(1+2*t₁)) := by
  have hg := (div_le_iff₀ (by positivity : 0 < 2*m)).mp hgap
  have hpos : 0 < 1/(2*m) := by positivity
  have ht₂ : 0 < t₂ := by linarith
  have ht₁max : t₁ ≤ 11/5 := by linarith
  have h := Analytic.log_diff_lower (show 0 < t₁/(1+2*t₁) by positivity)
    (show 0 < t₂/(1+2*t₂) by positivity)
  have he : 1-(t₁/(1+2*t₁))/(t₂/(1+2*t₂))=(t₂-t₁)/(t₂*(1+2*t₁)) := by
    field_simp
    ring
  rw [he] at h
  apply le_trans _ h
  apply (div_le_div_iff₀ (by positivity : 0 < 24*m) (by positivity : 0 < t₂*(1+2*t₁))).2
  have hprod : t₂*(1+2*t₁) ≤ (11/5)*(27/5) := by gcongr <;> linarith
  nlinarith

theorem replace_ref_upper_margin (q p i : ℕ) (hi : 1 < i)
    (hlo : 8*(q+p) ≤ 25*(i-1)) (hhi : 25*(i+1) ≤ 17*(q+p)) :
    1/(24*((q+p:ℕ):ℝ)) ≤ 
      (logCoeff (weighted q p*low) i-logCoeff (weighted q p*low) (i-1))-
      (logCoeff (weighted q p*high) (i+1)-logCoeff (weighted q p*high) i) := by
  have hh := replace_t_upper ((q+p:ℕ):ℝ)
    (invRankRatio q p i) (invRankRatio q p (i+1))
    (by exact_mod_cast (show 0 < q+p by omega))
    (invRank_pos q p i (by omega) (by omega))
    (invRank_central_upper q p (i+1) (by omega) hhi)
    (invRank_curvature q p i (by omega) (by omega) hhi).1
  have hl₀ := log_weight_factor q p (i-1) 1 (by norm_num) (by omega) (by omega)
  have hl₁ := log_weight_factor q p i 1 (by norm_num) (by omega) (by omega)
  have hh₀ := log_weight_factor q p i 2 (by norm_num) (by omega) (by omega)
  have hh₁ := log_weight_factor q p (i+1) 2 (by norm_num) (by omega) (by omega)
  simp only [C_1,one_mul,Int.cast_one] at hl₀ hl₁
  change logCoeff (weighted q p*low) (i-1) = _ at hl₀
  change logCoeff (weighted q p*low) i = _ at hl₁
  norm_num at hh₀ hh₁
  change logCoeff (weighted q p*high) i = _ at hh₀
  change logCoeff (weighted q p*high) (i+1) = _ at hh₁
  have ht₀ := log_prev_ratio q p i (by omega) (by omega)
  have ht₁ := log_prev_ratio q p (i+1) (by omega) (by omega)
  rw [show i+1-1=i by omega] at ht₁
  have hd := (invRank_curvature q p (i-1) (by omega) hlo (by omega)).1
  rw [show i-1+1=i by omega] at hd
  have hmono : invRankRatio q p (i-1) ≤ invRankRatio q p i := by
    have hpos : 0 < 1/(2*((q+p:ℕ):ℝ)) := by
      have hm : 0 < ((q+p:ℕ):ℝ) := by exact_mod_cast (show 0 < q+p by omega)
      positivity
    linarith only [hpos,hd]
  have hl : Real.log (1+invRankRatio q p (i-1)) ≤ Real.log (1+invRankRatio q p i) := by
    apply Real.log_le_log (by have h := invRank_nonneg q p (i-1); positivity)
    linarith
  rw [Real.log_div,Real.log_div] at hh
  · rw [hl₀,hl₁,hh₀,hh₁]
    linarith only [hh,ht₀,ht₁,hl]
  all_goals
    have hp₀ := invRank_pos q p i (by omega) (by omega)
    have hp₁ := invRank_pos q p (i+1) (by omega) (by omega)
    positivity

end ShortSpider
