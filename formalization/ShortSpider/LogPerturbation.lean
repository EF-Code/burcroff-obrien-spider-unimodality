import ShortSpider.PerturbationSlope

namespace ShortSpider
open Polynomial
open Real

namespace Analytic

theorem exp_threshold_wide (s : ℕ) (hs : 539 ≤ s) :
    80*(38*((s:ℝ)+1)+17)  <  Real.exp (((s:ℝ)-1)/36) := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : (8/3 : ℝ)  <  Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (8/3 : ℝ)^14  <  (Real.exp 1)^14 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    have h₂ : 1+34/36  ≤  Real.exp (34/36:ℝ) := by linarith [Real.add_one_le_exp (34/36:ℝ)]
    calc
      80*(38*((539:ℝ)+1)+17)  <  (8/3 : ℝ)^14*(1+34/36) := by norm_num
      _  <  Real.exp 14*(1+34/36) := by gcongr; norm_num; exact hpow
      _  ≤  Real.exp 14*Real.exp (34/36) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> norm_num
  | succ s hs ih =>
    push_cast
    have hs' : (539:ℝ) ≤ s := by exact_mod_cast hs
    have hE : 1+1/36  ≤  Real.exp (1/36:ℝ) := by linarith [Real.add_one_le_exp (1/36:ℝ)]
    calc
      80*(38*(((s:ℝ)+1)+1)+17)  <  (80*(38*((s:ℝ)+1)+17))*(1+1/36) := by nlinarith
      _  ≤  (80*(38*((s:ℝ)+1)+17))*Real.exp (1/36:ℝ) := by gcongr
      _  <  Real.exp (((s:ℝ)-1)/36)*Real.exp (1/36:ℝ) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring

theorem perturbation_wide {m s E t₁ t₂ H₁ H₂ : ℝ}
    (hm : 0 < m) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (htmax : t₂ ≤ 11/5)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hHmax : H₁ ≤ E)
    (hdt : |t₂-t₁| ≤ 17/m) (hdH : |H₂-H₁| ≤ 17*s*E/m) :
    |Real.log (1+t₂*H₂)-Real.log (1+t₁*H₁)| ≤ (38*s+17)*E/m := by
  have hlog := log_lipschitz_one
    (show 1 ≤ 1+t₂*H₂ by nlinarith [mul_nonneg ht₂ hH₂]) (show 1 ≤ 1+t₁*H₁ by nlinarith [mul_nonneg ht₁ hH₁])
  calc
    _  ≤  |(1+t₂*H₂)-(1+t₁*H₁)| := hlog
    _ = |t₂*(H₂-H₁)+(t₂-t₁)*H₁| := by congr 1 <;> ring
    _  ≤  |t₂*(H₂-H₁)| + |(t₂-t₁)*H₁| := abs_add_le _ _
    _ = t₂ * |H₂-H₁| + |t₂-t₁| * H₁ := by rw [abs_mul,abs_mul,abs_of_nonneg ht₂,abs_of_nonneg hH₁]
    _  ≤  (11/5)*(17*s*E/m)+(17/m)*E := by gcongr
    _ = ((11/5)*(17*s*E)+17*E)/m := by ring
    _  ≤  (38*s+17)*E/m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith [mul_nonneg hs hE]

theorem wide_less_margin (s : ℕ) (hs : 539 ≤ s) (m : ℝ) (hm : 0 < m) :
    2*(38*((s:ℝ)+1)+17)*Real.exp (-(((s:ℝ)-1)/36))/m  <  1/(40*m) := by
  rw [Real.exp_neg]
  have he := exp_threshold_wide s hs
  have hp := Real.exp_pos (((s:ℝ)-1)/36)
  have hh : 2*(38*((s:ℝ)+1)+17)/Real.exp (((s:ℝ)-1)/36)  <  1/40 := by
    apply (div_lt_iff₀ hp).2
    linarith
  calc
    _  <  (1/40)/m := by simpa only [div_eq_mul_inv,mul_assoc] using div_lt_div_of_pos_right hh hm
    _ = _ := by ring
end Analytic

noncomputable def logCorrection (a b c i : ℕ) : ℝ :=
    Real.log (1+invRankRatio (a+c) (b+c) i*successfulRatio a b c (i-1))

theorem invRank_nonneg (q p i : ℕ) : 0 ≤ invRankRatio q p i :=
  div_nonneg (by exact_mod_cast (weighted_rankBounds q p).1 (i-1))
    (by exact_mod_cast (weighted_rankBounds q p).1 i)

theorem invRank_central_upper (q p i : ℕ) (hi : 0 < i)
    (hhi : 25*i ≤ 17*(q+p)) :
    invRankRatio q p i ≤ 11/5 := by
  have hdeg : i ≤ q+p := by omega
  have hp : 0 < ((weighted q p).coeff i:ℝ) := by exact_mod_cast weighted_positive q p i hdeg
  have h := (weighted_rankBounds q p).2 (i-1)
  rw [show i-1+1=i by omega] at h
  have h' : ((q:ℝ)+p-(↑(i-1):ℝ))*((weighted q p).coeff (i-1):ℝ) ≤ 
    ((↑(i-1):ℝ)+1)*((weighted q p).coeff i:ℝ) := by exact_mod_cast h.1
  rw [Nat.cast_sub (by omega : 1 ≤ i)] at h'
  norm_num at h'
  have hhi' : 25*(i:ℝ) ≤ 17*((q:ℝ)+p) := by exact_mod_cast hhi
  have hmarg : 5*(i:ℝ) ≤ 11*((q:ℝ)+p-i+1) := by linarith
  have hc : 0 < ((q:ℝ)+p-i+1) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hmarg hp.le
  have h₂ := mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 5)
  unfold invRankRatio
  apply (div_le_iff₀ hp).2
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [h₁,h₂]

theorem logCorrection_slope (a b c i : ℕ) (hm : 539 ≤ a+b+2*c)
    (hi : 0 < i) (hlo : 8*(a+b+2*c) ≤ 25*(i-1)) (hhi : 25*(i+1) ≤ 17*(a+b+2*c)) :
    |logCorrection a b c (i+1)-logCorrection a b c i| ≤ 
      (38*((a:ℝ)+c)+17)*Real.exp (-((a+c:ℕ):ℝ)/36)/((a:ℝ)+b+2*c) := by
  let m := a+b+2*c
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdt := invRank_curvature (a+c) (b+c) i hi (by omega) (by omega)
  have hdt' : |invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i| ≤ 17/(m:ℝ) := by
    have hpos : 0 ≤ invRankRatio (a+c) (b+c) (i+1)-invRankRatio (a+c) (b+c) i := by
      apply le_trans _ hdt.1
      positivity
    rw [abs_of_nonneg hpos]
    simpa [show a+c+(b+c)=m by omega] using hdt.2
  have hH := successfulRatio_slope a b c (i-1) hm hlo (by omega)
  have hb₀ := successfulRatio_bounds a b c (i-1) (by omega) hm hlo
  have hb₁ := successfulRatio_bounds a b c i (by omega) hm (by omega)
  rw [show i-1+1=i by omega] at hH
  have hdH : |successfulRatio a b c i-successfulRatio a b c (i-1)| ≤ 
      17*((a:ℝ)+c)*Real.exp (-((a+c:ℕ):ℝ)/36)/(m:ℝ) := by
    rw [abs_sub_comm,abs_of_nonneg hH.1]
    simpa [m,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hH.2
  unfold logCorrection
  rw [show i+1-1=i by omega]
  have hh := Analytic.perturbation_wide (m:=(m:ℝ)) (s:=(a:ℝ)+c)
    (E:=Real.exp (-((a+c:ℕ):ℝ)/36))
    hm' (by positivity) (Real.exp_pos _).le
    (invRank_nonneg _ _ _) (invRank_nonneg _ _ _)
    (invRank_central_upper _ _ _ (by omega) (by omega))
    hb₀.1 hb₁.1 hb₀.2 hdt' hdH
  simpa [m] using hh

theorem actual_log_factor (a b c i : ℕ) (hi : 0 < i) (hdeg : i ≤ a+b+2*c) :
    Real.log ((omissionPoly a b c).coeff i:ℝ)=
      Real.log ((reference a b c).coeff i:ℝ)+logCorrection a b c i := by
  have hp : 0 < ((reference a b c).coeff i:ℝ) := by exact_mod_cast reference_positive a b c i hdeg
  have hp' : 0 < ((reference a b c).coeff (i-1):ℝ) := by exact_mod_cast reference_positive a b c (i-1) (by omega)
  have hs : 0 ≤ ((successful a b c).coeff (i-1):ℝ) := by exact_mod_cast (successful_bounded a b c (i-1)).1
  have hcoef := omission_coeff_succ a b c (i-1)
  rw [show i-1+1=i by omega] at hcoef
  have hw : weighted (a+c) (b+c)=reference a b c := rfl
  unfold logCorrection invRankRatio successfulRatio
  rw [hw,hcoef]
  push_cast
  have he : ((reference a b c).coeff i:ℝ)+((successful a b c).coeff (i-1):ℝ) =
    ((reference a b c).coeff i:ℝ)*(1+
      ((reference a b c).coeff (i-1):ℝ)/((reference a b c).coeff i:ℝ)*
      (((successful a b c).coeff (i-1):ℝ)/((reference a b c).coeff (i-1):ℝ))) := by
    field_simp
    ring
  rw [he,Real.log_mul (ne_of_gt hp)]
  positivity

end ShortSpider
