import ShortSpider.Modes
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ShortSpider.Analytic

open Real

/-- Explicit numerical threshold used in the central perturbation argument.
The same arithmetic remains valid at s=539, needed when an extension
decreases a+c by one. -/
theorem exp_threshold (s : ℕ) (hs : 539≤s) :
    80*(16*((s:ℝ)+1)+33) < Real.exp (((s:ℝ)-1)/36) := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : (8/3 : ℝ) < Real.exp 1 := by
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (8/3 : ℝ)^14 < (Real.exp 1)^14 := by
      gcongr
    have hp : (Real.exp 1)^14 = Real.exp 14 := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc
      80*(16*((539:ℝ)+1)+33) < (8/3 : ℝ)^14 := by norm_num
      _ < (Real.exp 1)^14 := hpow
      _ = Real.exp 14 := hp
      _ < Real.exp (((539:ℝ)-1)/36) := Real.exp_lt_exp.mpr (by norm_num)
  | succ s hs ih =>
    push_cast
    have hs' : (539:ℝ)≤s := by exact_mod_cast hs
    have hE : 1+1/36 ≤ Real.exp (1/36:ℝ) := by
      linarith [Real.add_one_le_exp (1/36:ℝ)]
    have hpos : 0 < Real.exp (1/36:ℝ) := Real.exp_pos _
    calc
      80*(16*(((s:ℝ)+1)+1)+33) <
          (80*(16*((s:ℝ)+1)+33))*(1+1/36) := by nlinarith
      _ ≤ (80*(16*((s:ℝ)+1)+33))*Real.exp (1/36:ℝ) := by
        gcongr
      _ < Real.exp (((s:ℝ)-1)/36)*Real.exp (1/36:ℝ) := by
        gcongr
      _ = Real.exp ((((s:ℝ)+1)-1)/36) := by
        rw [← Real.exp_add]
        congr 1 <;> ring

theorem perturbation_less_margin (s : ℕ) (hs : 539≤s) (m : ℝ) (hm : 0<m) :
    2*(16*((s:ℝ)+1)+33)*Real.exp (-(((s:ℝ)-1)/36))/m < 1/(40*m) := by
  rw [Real.exp_neg]
  have he := exp_threshold s hs
  have hp : 0<Real.exp (((s:ℝ)-1)/36) := Real.exp_pos _
  have hh : 2*(16*((s:ℝ)+1)+33)/Real.exp (((s:ℝ)-1)/36) < 1/40 := by
    apply (div_lt_iff₀ hp).2
    linarith
  calc
    _ < (1/40)/m := by simpa only [div_eq_mul_inv,mul_assoc] using (div_lt_div_of_pos_right hh hm)
    _ = _ := by ring

/-- The central interval contains all conservatively needed indices
for degrees m-1, m, and m+1. -/
theorem central_interval_containment {m M i : ℝ}
    (hm : 540≤m) (hM₁ : m-1≤M) (hM₂ : M≤m+1)
    (hi₁ : m/3-4 ≤ i) (hi₂ : i ≤ 2*m/3+5) :
    8*M/25 ≤ i ∧ i ≤ 17*M/25 := by
  constructor <;> linarith

/-- Bound on the weighted addition ratio after removing at most two
specified bits, at every central rank in the manuscript. -/
theorem central_addition_ratio (m : ℝ) (hm : 539≤m) :
    2*(68*m/100+1)/(32*m/100-1) < 9/2 := by
  apply (div_lt_iff₀ (by linarith : 0<32*m/100-1)).2
  linarith

/-- The inequalities behind one-bit and pair-completion log-derivative
lower bounds. They are stated on positive coefficient masses. -/
theorem distinguished_bit_bound {A B t : ℝ}
    (hA : 0≤A) (hB : 0<B) (ht0 : 0<t) (ht1 : t≤1)
    (hAB : A≤(9/2)*B) :
    (2/11 : ℝ) ≤ B/(A+t*B) := by
  have hden : 0<A+t*B := by positivity
  apply (le_div_iff₀ hden).2
  nlinarith

theorem designated_pair_bound {A B C u : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hC : 0<C) (hu0 : 1≤u) (hu1 : u≤2)
    (hAB : A≤(9/2)*B) (hBC : B≤(9/2)*C) :
    (1/36 : ℝ) ≤ C/(A+3*B+u*C) := by
  have hu : 0<u := by linarith
  have hden : 0<A+3*B+u*C := by positivity
  apply (le_div_iff₀ hden).2
  nlinarith

/-- Consecutive inverse coefficient ratios, abstracting the two exact
remaining-mass identities. -/
theorem inverse_ratio_difference {m i D E : ℝ}
    (hm : 0<m) (hi0 : 0 ≤ i) (hi1 : i ≤ 68*m/100)
    (hD : 32*m/100≤D) (hE : 32*m/100≤E)
    (hgap1 : 1≤D-E) (hgap2 : D-E≤2) (hEupper : E≤2*m) :
    1/(2*m) ≤ (i+1)/E - i/D ∧ (i+1)/E - i/D ≤ 17/m := by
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
  · have hu : 1/E≤(25/8)/m := by
      apply (div_le_div_iff₀ hEp hm).2
      linarith
    have hnum : i*(D-E) ≤ 2*(68*m/100) := by nlinarith
    have hden : (32*m/100)^2 ≤ E*D := by nlinarith
    have hfrac : i*(D-E)/(E*D) ≤ (425/32)/m := by
      apply (div_le_div_iff₀ (by positivity) hm).2
      have h₁ : i*(D-E)*m ≤ (34/25)*m^2 := by nlinarith
      have h₂ : (34/25)*m^2 ≤ (425/32)*(E*D) := by nlinarith
      linarith
    have hconst : (25/8)/m+(425/32)/m≤17/m := by
      rw [← add_div]
      gcongr
      norm_num
    linarith

theorem log_diff_lower {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    1-a/b ≤ Real.log b-Real.log a := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-- One-Lipschitz log on [1,∞), proved via log x ≤ x−1. -/
theorem log_lipschitz_one {a b : ℝ} (ha : 1≤a) (hb : 1≤b) :
    |Real.log a-Real.log b|≤|a-b| := by
  have hap : 0<a := by linarith
  have hbp : 0<b := by linarith
  by_cases hab : a≤b
  · have hl := Real.strictMonoOn_log.monotoneOn hap hbp hab
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := Real.log_le_sub_one_of_pos (div_pos hbp hap)
    rw [Real.log_div hbp.ne' hap.ne'] at h
    have hd : b/a-1≤b-a := by
      have he : b/a-1=(b-a)/a := by field_simp
      rw [he]
      apply (div_le_iff₀ hap).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)]
    linarith
  · have hba : b≤a := by linarith
    have hl := Real.strictMonoOn_log.monotoneOn hbp hap hba
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr hba)]
    have h := Real.log_le_sub_one_of_pos (div_pos hap hbp)
    rw [Real.log_div hap.ne' hbp.ne'] at h
    have hd : a/b-1≤a-b := by
      have he : a/b-1=(a-b)/b := by field_simp
      rw [he]
      apply (div_le_iff₀ hbp).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hb)]
    linarith

/-- Perturbation slope from the two proven scalar bounds. -/
theorem perturbation_slope {m s E t₁ t₂ H₁ H₂ : ℝ}
    (hm : 0<m) (hs : 0≤s) (hE : 0≤E)
    (ht₁ : 0≤t₁) (ht₂ : 0≤t₂) (htmax : t₂≤11/5)
    (hH₁ : 0≤H₁) (hH₂ : 0≤H₂) (hHmax : H₁≤E)
    (hdt : |t₂-t₁|≤17/m) (hdH : |H₂-H₁|≤7*(s+1)*E/m) :
    |Real.log (1+t₂*H₂)-Real.log (1+t₁*H₁)|≤(16*s+33)*E/m := by
  have hlog := log_lipschitz_one
    (show 1≤1+t₂*H₂ by nlinarith [mul_nonneg ht₂ hH₂]) (show 1≤1+t₁*H₁ by nlinarith [mul_nonneg ht₁ hH₁])
  calc
    _ ≤ |(1+t₂*H₂)-(1+t₁*H₁)| := hlog
    _ = |t₂*(H₂-H₁)+(t₂-t₁)*H₁| := by congr 1 <;> ring
    _ ≤ |t₂*(H₂-H₁)| + |(t₂-t₁)*H₁| := abs_add_le _ _
    _ = t₂ * |H₂-H₁| + |t₂-t₁| * H₁ := by rw [abs_mul,abs_mul,abs_of_nonneg ht₂,abs_of_nonneg hH₁]
    _ ≤ (11/5)*(7*(s+1)*E/m)+(17/m)*E := by gcongr
    _ = ((11/5)*(7*(s+1)*E)+17*E)/m := by ring
    _ ≤ (16*s+33)*E/m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith [mul_nonneg hs hE]


/-- Positive margin for adding a low-weight bit: ratio 1+t. -/
theorem adding_bit_lower (m t₁ t₂ : ℝ) (hm : 0<m) (ht : 0<t₁)
    (hmax : t₂≤11/5) (hgap : 1/(2*m)≤t₂-t₁) :
    1/(7*m) ≤ Real.log (1+t₂)-Real.log (1+t₁) := by
  have hg := (div_le_iff₀ (by positivity : 0<2*m)).mp hgap
  have ht₂ : 0<t₂ := by
    have : 0<1/(2*m) := by positivity
    linarith
  have h := log_diff_lower (show 0<1+t₁ by positivity) (show 0<1+t₂ by positivity)
  have he : 1-(1+t₁)/(1+t₂) = (t₂-t₁)/(1+t₂) := by field_simp <;> ring
  rw [he] at h
  apply le_trans _ h
  apply (div_le_div_iff₀ (by positivity : 0<7*m) (by positivity : 0<1+t₂)).2
  nlinarith

/-- Positive margin for the shifted ratio t/(1+t). -/
theorem adding_bit_upper (m t₁ t₂ : ℝ) (hm : 0<m) (ht : 0<t₁)
    (hmax : t₂≤11/5) (hgap : 1/(2*m)≤t₂-t₁) :
    1/(15*m) ≤ Real.log (t₂/(1+t₂))-Real.log (t₁/(1+t₁)) := by
  have hg := (div_le_iff₀ (by positivity : 0<2*m)).mp hgap
  have ht₂ : 0<t₂ := by
    have : 0<1/(2*m) := by positivity
    linarith
  have ht₁max : t₁≤11/5 := by
    have : 0<1/(2*m) := by positivity
    linarith
  have h := log_diff_lower (show 0<t₁/(1+t₁) by positivity) (show 0<t₂/(1+t₂) by positivity)
  have he : 1-(t₁/(1+t₁))/(t₂/(1+t₂)) = (t₂-t₁)/(t₂*(1+t₁)) := by
    field_simp
    ring
  rw [he] at h
  apply le_trans _ h
  apply (div_le_div_iff₀ (by positivity : 0<15*m) (by positivity : 0<t₂*(1+t₁))).2
  have hprod : t₂*(1+t₁)≤(11/5)*(16/5) := by gcongr <;> linarith
  nlinarith

/-- Positive margin for replacing a low bit with a high bit:
ratio (1+2t)/(1+t). -/
theorem replacing_bit_lower (m t₁ t₂ : ℝ) (hm : 0<m) (ht : 0<t₁)
    (hmax : t₂≤11/5) (hgap : 1/(2*m)≤t₂-t₁) :
    1/(35*m) ≤ Real.log ((1+2*t₂)/(1+t₂)) -
      Real.log ((1+2*t₁)/(1+t₁)) := by
  have hg := (div_le_iff₀ (by positivity : 0<2*m)).mp hgap
  have ht₂ : 0<t₂ := by
    have : 0<1/(2*m) := by positivity
    linarith
  have ht₁max : t₁≤11/5 := by
    have : 0<1/(2*m) := by positivity
    linarith
  have h := log_diff_lower (show 0<(1+2*t₁)/(1+t₁) by positivity)
    (show 0<(1+2*t₂)/(1+t₂) by positivity)
  have he : 1-((1+2*t₁)/(1+t₁))/((1+2*t₂)/(1+t₂)) =
      (t₂-t₁)/((1+t₁)*(1+2*t₂)) := by field_simp <;> ring
  rw [he] at h
  apply le_trans _ h
  apply (div_le_div_iff₀ (by positivity : 0<35*m) (by positivity : 0<(1+t₁)*(1+2*t₂))).2
  have hprod : (1+t₁)*(1+2*t₂)≤(16/5)*(27/5) := by gcongr <;> linarith
  nlinarith

/-- Lower bound on the logarithmic Newton curvature reserve. -/
theorem newton_log_reserve (m i : ℝ) (hm : 2≤m) (hi : 0 < i) (him : i < m) :
    1/m ≤ -Real.log (i*(m-i)/((i+1)*(m-i+1))) := by
  have hmi : 0<m-i := by linarith
  have hden : 0<(i+1)*(m-i+1) := by positivity
  have hn : 0 < i*(m-i)/((i+1)*(m-i+1)) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hn
  have h : 1/m ≤ 1-i*(m-i)/((i+1)*(m-i+1)) := by
    have he : 1-i*(m-i)/((i+1)*(m-i+1))=(m+1)/((i+1)*(m-i+1)) := by
      field_simp
      ring
    rw [he]
    apply (div_le_div_iff₀ (by linarith : 0<m) hden).2
    have hsq : 0≤(2*i-m)^2 := sq_nonneg _
    have hmprod : 0≤(m-2)*(3*m+2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  linarith

/-- A strict reference slope margin survives two bounded logarithmic errors. -/
theorem margin_survives {r e₁ e₂ B₁ B₂ g : ℝ}
    (hr : g≤r) (h₁ : |e₁|≤B₁) (h₂ : |e₂|≤B₂) (hgap : B₁+B₂<g) :
    0<r+e₁-e₂ := by
  have := (abs_le.mp h₁).1
  have := (abs_le.mp h₂).2
  linarith

end ShortSpider.Analytic
