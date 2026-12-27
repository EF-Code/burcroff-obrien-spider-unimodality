import ShortSpider.TightSuppression
import ShortSpider.GraphAssembly
namespace ShortSpider
open Polynomial

theorem analytic_unimodal_weak {P S : Polynomial ℤ} {m : ℕ}
    (hm : 290     ≤     m) (hP : RankBounds P m) (h0 : 0     <     P.coeff 0)
    (hNew : Newton P m)
    (hS : ∀ i, 0     ≤     S.coeff i ∧ S.coeff i     ≤     P.coeff i)
    (hLC : SeqLC S.coeff) (hLR : LR S.coeff P.coeff)
    (hsupp : ∀ i, 8*m     ≤     25*i → (m:ℤ)*S.coeff i     ≤     P.coeff i) :
    ∃ p, HasMode (P+X*S).coeff p := by
  let F := P+X*S
  let L := m/3
  let U := (2*m+1)/3+1
  have hLU : L     ≤     U := by dsimp [L,U]; omega
  have hUm : U     ≤     m := by dsimp [U]; omega
  have hcoef0 : F.coeff 0=P.coeff 0 := by simp [F]
  have hcoef : ∀ i, F.coeff (i+1)=P.coeff (i+1)+S.coeff i := by
    intro i
    rw [show F=P+X*S by rfl,coeff_add,mul_comm X,coeff_mul_X]
  have hprefix : ∀ i     <     L, F.coeff i     ≤     F.coeff (i+1) := by
    intro i hi
    exact (strict_prefix_from_rankBounds hP h0 S.coeff F.coeff hS hcoef0 hcoef i (by dsimp [L] at hi; omega)).le
  have hSsuffix : ∀ i, 2*m     ≤     3*i+1 → S.coeff (i+1)     ≤     S.coeff i := by
    intro i hi
    have hh := reference_suffix hP i hi
    have hrel := hLR i (i+1) (by omega)
    by_cases hp : i     ≤     m
    · exact le_of_mul_le_mul_right (hrel.trans (mul_le_mul_of_nonneg_left hh (hS i).1))
        (rankBounds_pos hP h0 i hp)
    · have hz := rankBounds_zero_above hP (i:=i+1) (by omega)
      have hle := (hS (i+1)).2
      rw [hz] at hle
      exact hle.trans (hS i).1
  have hsuffix : ∀ i, U     ≤     i → F.coeff (i+1)     ≤     F.coeff i := by
    intro i hi
    have hidx : i=i-1+1 := by dsimp [U] at hi; omega
    have hprev := hcoef (i-1)
    rw [← hidx] at hprev
    rw [hcoef,hprev]
    exact add_le_add (reference_suffix hP i (by dsimp [U] at hi; omega))
      (by simpa only [← hidx] using hSsuffix (i-1) (by dsimp [U] at hi; omega))
  have hpos : ∀ i, L     ≤     i → i     ≤     U → 0     <     F.coeff i := by
    intro i hli hi
    have hp := rankBounds_pos hP h0 i (hi.trans hUm)
    cases i with
    | zero => simpa [hcoef0] using hp
    | succ i =>
      rw [hcoef]
      linarith [(hS i).1]
  have hdet : ∀ i, L     ≤     i → i+1     <     U → F.coeff i*F.coeff (i+2)     ≤     F.coeff (i+1)^2 := by
    intro i hi hui
    have hh := central_lc_from_suppression hP hNew (fun j => (hS j).1) hLC hLR
      (k:=i+1) (by dsimp [L] at hi; omega) (by omega : i+1     <     m)
      (hsupp (i+1-2) (by dsimp [L] at hi; omega))
    simpa [F] using hh
  let f : ℕ→ℝ := fun i => F.coeff i
  obtain ⟨p,_,_,hp⟩ := centralLogConcavity_hasMode f L U hLU
    (fun i hi => by dsimp [f]; exact_mod_cast hprefix i hi)
    (fun i hi => by dsimp [f]; exact_mod_cast hsuffix i hi)
    (fun i hi hi' => by dsimp [f]; exact_mod_cast hpos i hi hi')
    (fun i hi hi' => by dsimp [f]; exact_mod_cast hdet i hi hi')
  refine ⟨p,?_,?_⟩
  · intro i hi
    have hh := hp.1 i hi
    dsimp [f] at hh
    exact_mod_cast hh
  · intro i hi
    have hh := hp.2 i hi
    dsimp [f] at hh
    exact_mod_cast hh

def tightMask (a c : ℕ) : Bool :=
  decide (300    ≤    a+2*c ∧
    880*(38*(a+c+1)+17)*9^a*139^c     <     9*11^a*143^c)

theorem tightMask_sound (a c : ℕ) (h : tightMask a c=true) :
    300    ≤    a+2*c ∧
      880*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c    <    9 := by
  unfold tightMask at h
  obtain ⟨hm,hh⟩ := of_decide_eq_true h
  refine ⟨hm,?_⟩
  have hreal : 880*(38*((a:ℝ)+c+1)+17)*9^a*139^c    <    9*11^a*143^c := by exact_mod_cast hh
  unfold tightAmplitude
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0    <    (11:ℝ)^a*143^c)).2
  nlinarith only [hreal]

theorem tightAmplitude_scale (a c : ℕ) (h : tightMask a c=true) :
    (3*((a:ℝ)+c)+2)*tightAmplitude a c    ≤    1 := by
  have hh := (tightMask_sound a c h).2
  have hnon := tightAmplitude_nonneg a c
  have hS : 0    ≤    (a:ℝ)+c := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (show 9*(3*((a:ℝ)+c)+2)    ≤    880*(38*((a:ℝ)+c+1)+17) by linarith) hnon
  nlinarith only [hh,h₁]

theorem scale_tight_of_bound {a b c : ℕ} (hm : a+b+2*c    ≤    3*(a+c)+2)
    (hscale : (3*((a:ℝ)+c)+2)*tightAmplitude a c    ≤    1) :
    (a+b+2*c:ℝ)*tightAmplitude a c    ≤    1 := by
  have hm' : (a:ℝ)+b+2*c    ≤    3*((a:ℝ)+c)+2 := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right hm' (tightAmplitude_nonneg a c)).trans hscale

theorem analytic_tight_small_b (a b c : ℕ) (hm : 290    ≤    a+b+2*c)
    (hscale : (a+b+2*c:ℝ)*tightAmplitude a c    ≤    1) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  rw [omissionPoly_eq_reference]
  apply analytic_unimodal_weak (m:=a+b+2*c) hm (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (successful_bounded a b c) (successful_lc a b c) (successful_lr_reference a b c)
  intro i hi
  have hsupp := successful_suppression_tight a b c i (by omega) hi
  have hmul := mul_le_mul_of_nonneg_left hsupp (show 0    ≤    (a+b+2*c:ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hscale
    (show 0    ≤    ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 (i))
  have hreal : (a+b+2*c:ℝ)*((successful a b c).coeff i:ℝ)    ≤    ((reference a b c).coeff i:ℝ) := by
    nlinarith only [hmul,hmul']
  exact_mod_cast hreal

theorem uncorrected_tight_small_b (a b c : ℕ) (hm : 290    ≤    a+b+2*c)
    (hscale : (a+b+2*c:ℝ)*tightAmplitude a c    ≤    1) :
    ∃ p, HasMode (uncorrected a b c).coeff p := by
  unfold uncorrected
  apply analytic_unimodal_weak (m:=a+b+2*c) hm (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (fun i => ⟨switched_nonneg b c i,switched_le_reference a b c i⟩)
    (switched_lc b c) (switched_lr_reference a b c)
  intro i hi
  have hsupp := switched_suppression_tight a b c i (by omega) hi
  have hmul := mul_le_mul_of_nonneg_left hsupp (show 0    ≤    (a+b+2*c:ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hscale
    (show 0    ≤    ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 i)
  have hreal : (a+b+2*c:ℝ)*((switched b c).coeff i:ℝ)    ≤    ((reference a b c).coeff i:ℝ) := by
    nlinarith only [hmul,hmul']
  exact_mod_cast hreal

theorem uncorrected_tight_all_b (a b c : ℕ) (hm : 290    ≤    a+2*c)
    (hscale : (3*((a:ℝ)+c)+2)*tightAmplitude a c    ≤    1) :
    ∃ p, HasMode (uncorrected a b c).coeff p :=
  uncorrected_unimodal_from_base a b c (uncorrected_tight_small_b a 0 c (by omega)
    (scale_tight_of_bound (by omega) hscale))

theorem actual_tight_all_b (a b c : ℕ) (hm : 290    ≤    a+2*c)
    (hscale : (3*((a:ℝ)+c)+2)*tightAmplitude a c    ≤    1) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  by_cases ha : a=0
  · subst a
    by_cases hb : c+3    ≤    b
    · exact actual_unimodal_from_uncorrected b c hb (uncorrected_tight_all_b 0 b c hm hscale)
    · exact analytic_tight_small_b 0 b c (by omega) (scale_tight_of_bound (by omega) hscale)
  · rw [actual_eq_uncorrected a b c ha]
    exact uncorrected_tight_all_b a b c hm hscale

theorem masked_unimodal (a b c : ℕ) (h : tightMask a c=true) :
    ∃ p, HasMode (omissionPoly a b c).coeff p :=
  actual_tight_all_b a b c (by have hh := (tightMask_sound a c h).1; omega)
    (tightAmplitude_scale a c h)

theorem tightAmplitude_extension (a c A C : ℕ) (ha : a   ≤   A+1) (hc : c   ≤   C) :
    tightAmplitude A C   ≤   (11/9:ℝ)*tightAmplitude a c := by
  have h₁ := pow_le_pow_of_le_one (show 0   ≤   (9/11:ℝ) by norm_num)
    (show (9/11:ℝ)   ≤   1 by norm_num) ha
  have h₂ := pow_le_pow_of_le_one (show 0   ≤   (139/143:ℝ) by norm_num)
    (show (139/143:ℝ)   ≤   1 by norm_num) hc
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [pow_succ] at h₃
  unfold tightAmplitude
  linarith only [h₃]

theorem tightScale_extension (a c A C : ℕ) (h : tightMask a c=true)
    (ha : a   ≤   A+1) (hc : c   ≤   C) (hs : A+C   ≤   a+c+1) :
    (3*((A:ℝ)+C)+2)*tightAmplitude A C   ≤   1 := by
  have hmask := (tightMask_sound a c h).2
  have hB := tightAmplitude_extension a c A C ha hc
  have hs' : (A:ℝ)+C   ≤   (a:ℝ)+c+1 := by exact_mod_cast hs
  have hnon := tightAmplitude_nonneg A C
  have h₁ := mul_le_mul_of_nonneg_right (show 3*((A:ℝ)+C)+2   ≤   3*((a:ℝ)+c+1)+2 by linarith) hnon
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0   ≤   3*((a:ℝ)+c+1)+2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show (9:ℝ)*((11/9)*(3*((a:ℝ)+c+1)+2))   ≤   880*(38*((a:ℝ)+c+1)+17) by linarith [show 0   ≤   (a:ℝ)+c by positivity])
    (tightAmplitude_nonneg a c)
  nlinarith only [hmask,h₁,h₂,h₃]

theorem candidate_band_central_weak {m p M i : ℕ} (hm : 300   ≤   m)
    (hp₀ : m/3   ≤   p) (hp₁ : p   ≤   (2*m+1)/3+1)
    (hM₀ : m-1   ≤   M) (hM₁ : M   ≤   m+1) (hi₀ : p-2   ≤   i) (hi₁ : i   ≤   p+2) :
    8*M   ≤   25*i ∧ 25*i   ≤   17*M := by omega

theorem tight_budget (a c A C m M : ℕ) (hm : 0   <   m)
    (ha : a   ≤   A+1) (hc : c   ≤   C) (hs : A+C   ≤   a+c+1) (hM : m   ≤   M) :
    (38*((A:ℝ)+C)+17)*tightAmplitude A C/(M:ℝ)   ≤   
      (11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c/(m:ℝ) := by
  have hB := tightAmplitude_extension a c A C ha hc
  have hs' : (A:ℝ)+C   ≤   (a:ℝ)+c+1 := by exact_mod_cast hs
  have hm' : 0   <   (m:ℝ) := by exact_mod_cast hm
  have hM' : (m:ℝ)   ≤   (M:ℝ) := by exact_mod_cast hM
  have h₁ := mul_le_mul (show 38*((A:ℝ)+C)+17   ≤   38*((a:ℝ)+c+1)+17 by linarith)
    hB (tightAmplitude_nonneg A C) (by positivity)
  have h₂ : (38*((A:ℝ)+C)+17)*tightAmplitude A C   ≤   
    (11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c := by
    nlinarith only [h₁]
  calc
    _    ≤    ((11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c)/(M:ℝ) :=
      div_le_div_of_nonneg_right h₂ (by positivity)
    _    ≤    _ := div_le_div_of_nonneg_left (by have h := tightAmplitude_nonneg a c; positivity) hm' hM'

theorem tight_budget_margin (a c m : ℕ) (h : tightMask a c=true) (hm : 0   <   m) :
    2*((11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c/(m:ℝ))   <   1/(40*(m:ℝ)) := by
  have hh := (tightMask_sound a c h).2
  have hm' : 0   <   (m:ℝ) := by exact_mod_cast hm
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hm' (by positivity : 0   <   40*(m:ℝ))).2
  have hmarg : 2*(11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c*40   <   1 := by
    nlinarith only [hh]
  have ht := mul_lt_mul_of_pos_right hmarg hm'
  nlinarith only [ht]


theorem actual_step_via_tight_reference
    (a b c A B C p q : ℕ)
    (hmask : tightMask a c=true) (ha : a  ≤  A+1) (hc : c  ≤  C)
    (hS₁ : A+C  ≤  a+c+1) (hTargetBase : 290  ≤  A+2*C)
    (hM₀ : a+b+2*c    ≤    A+B+2*C) (hM₁ : A+B+2*C    ≤    a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (hlower : 1/(40*((a+b+2*c:ℕ):ℝ))    ≤    
      (logCoeff (reference A B C) p-logCoeff (reference A B C) (p-1))-
      (logCoeff (reference a b c) p-logCoeff (reference a b c) (p-1)))
    (hupper : 1/(40*((a+b+2*c:ℕ):ℝ))    ≤    
      (logCoeff (reference a b c) (p+1)-logCoeff (reference a b c) p)-
      (logCoeff (reference A B C) (p+2)-logCoeff (reference A B C) (p+1))) :
    p    ≤    q ∧ q    ≤    p+1 := by
  let m := a+b+2*c
  let M := A+B+2*C
  let s := a+c
  let S := A+C
  let E := (11/9:ℝ)*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c/(m:ℝ)
  have hm0 := (tightMask_sound a c hmask).1
  have hband := actual_firstMode_band a b c p hp
  have hm : 300    ≤    m := by omega
  have hpp : 3    <    p := by omega
  have hp1 : p-1+1=p := by omega
  have hp2 : 0    <    p-1 := by omega
  have hMp : p+2    ≤    M := by omega
  have hmp : p+2    ≤    m := by omega
  have hcentral : ∀ k, p-2    ≤    k → k    ≤    p+2 → 8*m    ≤    25*k ∧ 25*k    ≤    17*m :=
    fun k h₀ h₁ => candidate_band_central_weak hm hband.1 hband.2 (by omega) (by omega) h₀ h₁
  have hcentral' : ∀ k, p-2    ≤    k → k    ≤    p+2 → 8*M    ≤    25*k ∧ 25*k    ≤    17*M :=
    fun k h₀ h₁ => candidate_band_central_weak hm hband.1 hband.2 (by omega) (by omega) h₀ h₁
  have hE : 2*E  <  1/(40*(m:ℝ)) := tight_budget_margin a c m hmask (by omega)
  have hE' : E+E    <    1/(40*(m:ℝ)) := by linarith only [hE]
  have hbudget : ∀ i, p-1    ≤    i → i    ≤    p+1 →
      |logCorrection a b c (i+1)-logCorrection a b c i|    ≤    E := by
    intro i hi hi'
    have h := logCorrection_slope_tight a b c i (by omega) (by omega)
      (hcentral (i-1) (by omega) (by omega)).1
      (hcentral (i+1) (by omega) (by omega)).2
    have hb := tight_budget a c a c m m (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.trans (by simpa [E,m,s] using hb)
  have hbudget' : ∀ i, p-1    ≤    i → i    ≤    p+1 →
      |logCorrection A B C (i+1)-logCorrection A B C i|    ≤    E := by
    intro i hi hi'
    have h := logCorrection_slope_tight A B C i (by omega) (by omega)
      (hcentral' (i-1) (by omega) (by omega)).1
      (hcentral' (i+1) (by omega) (by omega)).2
    have hb := tight_budget a c A C m M (by omega) ha hc hS₁ (by omega)
    exact h.trans (by simpa [E,m,s,M,S] using hb)
  have h₁ := hbudget (p-1) (by omega) (by omega)
  have h₂ := hbudget' (p-1) (by omega) (by omega)
  rw [hp1] at h₁ h₂
  have h₃ := hbudget p (by omega) (by omega)
  have h₄ := hbudget' (p+1) (by omega) (by omega)
  have hlo := Analytic.margin_survives hlower h₂ h₁ hE'
  have hhi := Analytic.margin_survives hupper h₃ h₄ hE'
  have hfact : ∀ i, 0    <    i → i    ≤    m →
      logCoeff (omissionPoly a b c) i=logCoeff (reference a b c) i+logCorrection a b c i :=
    fun i hi hdeg => actual_log_factor a b c i hi hdeg
  have hfact' : ∀ i, 0    <    i → i    ≤    M →
      logCoeff (omissionPoly A B C) i=logCoeff (reference A B C) i+logCorrection A B C i :=
    fun i hi hdeg => actual_log_factor A B C i hi hdeg
  have hpre : logCoeff (omissionPoly a b c) (p-1)    ≤    logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p-1) (by omega)) (hp.1 _)
  have hpost : logCoeff (omissionPoly a b c) (p+1)    ≤    logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p+1) (by omega)) (hp.1 _)
  rw [hfact _ (by omega) (by omega),hfact _ (by omega) (by omega)] at hpre hpost
  have hleft : logCoeff (omissionPoly A B C) (p-1)    <    logCoeff (omissionPoly A B C) p := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hlo,hpre]
  have hright : logCoeff (omissionPoly A B C) (p+2)    <    logCoeff (omissionPoly A B C) (p+1) := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hhi,hpost]
  obtain ⟨q',hq'⟩ := actual_tight_all_b A B C hTargetBase (tightScale_extension a c A C hmask ha hc hS₁)
  have hqm := firstMode_hasMode hq' hq
  exact strict_adjacent_mode_step (by omega) hqm
    (coeff_lt_of_logCoeff_lt (actual_positive A B C p (by omega)) hleft)
    (coeff_lt_of_logCoeff_lt (actual_positive A B C (p+1) (by omega)) hright)


theorem add_tight_extension_step (a b c A B C p q : ℕ)
    (hmask : tightMask a c=true) (ha : a  ≤  A+1) (hc : c  ≤  C)
    (hS₁ : A+C  ≤  a+c+1) (hTargetBase : 290  ≤  A+2*C)
    (hM₀ : a+b+2*c   ≤   A+B+2*C) (hM₁ : A+B+2*C   ≤   a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (href : reference A B C = reference a b c*low) : p   ≤   q ∧ q   ≤   p+1 := by
  let m := a+b+2*c
  have hm0 := (tightMask_sound a c hmask).1
  have hm : 300   ≤   m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hcentral : ∀ i, p-2   ≤   i → i   ≤   p+2 → 8*m   ≤   25*i ∧ 25*i   ≤   17*m :=
    fun i hi hi' => candidate_band_central_weak hm hpband.1 hpband.2 (by omega) (by omega) hi hi'
  have h₁ := add_ref_lower_margin (a+c) (b+c) (p-1) (by omega)
    (by have hh := (hcentral (p-1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral p (by omega) (by omega)).2; omega)
  have h₂ := add_ref_upper_margin (a+c) (b+c) (p+1) (by omega)
    (by have hh := (hcentral (p+1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral (p+2) (by omega) (by omega)).2; omega)
  have hw : weighted (a+c) (b+c)=reference a b c := rfl
  rw [hw,← href,show p-1+1=p by omega,show a+c+(b+c)=m by omega] at h₁
  rw [hw,← href,show p+1-1=p by omega,show a+c+(b+c)=m by omega] at h₂
  have hm' : 0   <   (m:ℝ) := by exact_mod_cast (show 0   <   m by omega)
  have hm₁ : 1/(40*(m:ℝ))   ≤   1/(7*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(40*(m:ℝ))   ≤   1/(15*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_tight_reference a b c A B C p q hmask ha hc hS₁ hTargetBase hM₀ hM₁ hp hq
    (hm₁.trans h₁) (hm₂.trans h₂)


theorem masked_step_add1 (a b c p q : ℕ) (hmask : tightMask a c=true)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p   ≤   q ∧ q   ≤   p+1 := by
  have hm0 := (tightMask_sound a c hmask).1
  apply add_tight_extension_step a b c (a+1) b c p q hmask (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show a+1+c=a+c+1 by omega,pow_succ]
  ring


theorem masked_step_extend2 (a b c p q : ℕ) (hmask : tightMask a c=true) (hb : 0   <   b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p   ≤   q ∧ q   ≤   p+1 := by
  have hm0 := (tightMask_sound a c hmask).1
  apply add_tight_extension_step a b c a (b-1) (c+1) p q hmask (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show b-1+(c+1)=b+c by omega,show a+(c+1)=a+c+1 by omega,pow_succ]
  ring


theorem masked_step_extend1 (a b c p q : ℕ) (hmask : tightMask a c=true) (ha : 0   <   a)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p   ≤   q ∧ q   ≤   p+1 := by
  let m := a+b+2*c
  let M := m-1
  have hm0 := (tightMask_sound a c hmask).1
  have hm : 300   ≤   m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hcentral : ∀ i, p-2   ≤   i → i   ≤   p+2 → 8*M   ≤   25*i ∧ 25*i   ≤   17*M :=
    fun i hi hi' => candidate_band_central_weak hm hpband.1 hpband.2 (by omega) (by omega) hi hi'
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
  have hm' : 0   <   (M:ℝ) := by exact_mod_cast (show 0   <   M by omega)
  have hMe : (M:ℝ)   ≤   (m:ℝ) := by exact_mod_cast (show M   ≤   m by omega)
  have hm₁ : 1/(40*(m:ℝ))   ≤   1/(35*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(40*(m:ℝ))   ≤   1/(24*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_tight_reference a b c (a-1) (b+1) c p q hmask
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq (hm₁.trans h₁) (hm₂.trans h₂)


theorem tightMask_complete (a c : ℕ) (hm : 300 ≤ a+2*c)
    (h : 880*(38*((a:ℝ)+c+1)+17)*tightAmplitude a c < 9) : tightMask a c=true := by
  unfold tightMask
  apply decide_eq_true
  refine ⟨hm,?_⟩
  unfold tightAmplitude at h
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc] at h
  have hh := (div_lt_iff₀ (by positivity : 0 < (11:ℝ)^a*143^c)).mp h
  have hreal : 880*(38*((a:ℝ)+c+1)+17)*9^a*139^c < 9*11^a*143^c := by nlinarith only [hh]
  exact_mod_cast hreal

theorem tightMask_add_a (a c : ℕ) (h : tightMask a c=true) :
    tightMask (a+1) c=true := by
  obtain ⟨hm,hh⟩ := tightMask_sound a c h
  have hs : (150:ℝ) ≤ (a:ℝ)+c := by exact_mod_cast (show 150 ≤ a+c by omega)
  apply tightMask_complete (a+1) c (by omega)
  have he : tightAmplitude (a+1) c=(9/11:ℝ)*tightAmplitude a c := by
    unfold tightAmplitude; rw [pow_succ]; ring
  rw [he]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right
    (show 880*(38*((a:ℝ)+1+c+1)+17)*(9/11:ℝ) ≤ 880*(38*((a:ℝ)+c+1)+17) by linarith)
    (tightAmplitude_nonneg a c)
  nlinarith only [hh,h₁]

theorem tightMask_add_c (a c : ℕ) (h : tightMask a c=true) :
    tightMask a (c+1)=true := by
  obtain ⟨hm,hh⟩ := tightMask_sound a c h
  have hs : (150:ℝ) ≤ (a:ℝ)+c := by exact_mod_cast (show 150 ≤ a+c by omega)
  apply tightMask_complete a (c+1) (by omega)
  have he : tightAmplitude a (c+1)=(139/143:ℝ)*tightAmplitude a c := by
    unfold tightAmplitude; rw [pow_succ]; ring
  rw [he]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right
    (show 880*(38*((a:ℝ)+((c:ℝ)+1)+1)+17)*(139/143:ℝ) ≤ 880*(38*((a:ℝ)+c+1)+17) by linarith)
    (tightAmplitude_nonneg a c)
  nlinarith only [hh,h₁]

theorem tightMask_mono_a {a A c : ℕ} (ha : a ≤ A) (h : tightMask a c=true) :
    tightMask A c=true := by
  induction A,ha using Nat.le_induction with
  | base => exact h
  | succ A ha ih => exact tightMask_add_a A c ih

theorem tightMask_mono_c {a c C : ℕ} (hc : c ≤ C) (h : tightMask a c=true) :
    tightMask a C=true := by
  induction C,hc using Nat.le_induction with
  | base => exact h
  | succ C hc ih => exact tightMask_add_c a C ih

end ShortSpider
