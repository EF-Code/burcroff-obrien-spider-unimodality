import ShortSpider.LowDegreeMargins
set_option maxHeartbeats 1000000
namespace ShortSpider
open Polynomial

theorem analytic_unimodal_half_wide_lowDegree {P S : Polynomial ℤ} {m : ℕ}
    (hm : 60 ≤ m) (hP : RankBounds P m) (h0 : 0 < P.coeff 0)
    (hNew : Newton P m)
    (hS : ∀ i, 0 ≤ S.coeff i ∧ S.coeff i ≤ P.coeff i)
    (hLC : SeqLC S.coeff) (hLR : LR S.coeff P.coeff)
    (hpre : ∀ i < m/2, (P+X*S).coeff i ≤ (P+X*S).coeff (i+1))
    (hsupp : ∀ i, 9*m ≤ 20*i → (m:ℤ)*S.coeff i ≤ P.coeff i) :
    ∃ p, HasMode (P+X*S).coeff p := by
  let F := P+X*S
  let L := m/2
  let U := (2*m+1)/3+1
  have hLU : L ≤ U := by dsimp [L,U]; omega
  have hUm : U ≤ m := by dsimp [U]; omega
  have hcoef0 : F.coeff 0=P.coeff 0 := by simp [F]
  have hcoef : ∀ i, F.coeff (i+1)=P.coeff (i+1)+S.coeff i := by
    intro i
    rw [show F=P+X*S by rfl,coeff_add,mul_comm X,coeff_mul_X]
  have hprefix : ∀ i < L, F.coeff i ≤ F.coeff (i+1) := hpre
  have hSsuffix : ∀ i, 2*m ≤ 3*i+1 → S.coeff (i+1) ≤ S.coeff i := by
    intro i hi
    have hh := reference_suffix hP i hi
    have hrel := hLR i (i+1) (by omega)
    by_cases hp : i ≤ m
    · exact le_of_mul_le_mul_right (hrel.trans (mul_le_mul_of_nonneg_left hh (hS i).1))
        (rankBounds_pos hP h0 i hp)
    · have hz := rankBounds_zero_above hP (i:=i+1) (by omega)
      have hle := (hS (i+1)).2
      rw [hz] at hle
      exact hle.trans (hS i).1
  have hsuffix : ∀ i, U ≤ i → F.coeff (i+1) ≤ F.coeff i := by
    intro i hi
    have hidx : i=i-1+1 := by dsimp [U] at hi; omega
    have hprev := hcoef (i-1)
    rw [← hidx] at hprev
    rw [hcoef,hprev]
    exact add_le_add (reference_suffix hP i (by dsimp [U] at hi; omega))
      (by simpa only [← hidx] using hSsuffix (i-1) (by dsimp [U] at hi; omega))
  have hpos : ∀ i, L ≤ i → i ≤ U → 0 < F.coeff i := by
    intro i hli hi
    have hp := rankBounds_pos hP h0 i (hi.trans hUm)
    cases i with
    | zero => simpa [hcoef0] using hp
    | succ i =>
      rw [hcoef]
      linarith [(hS i).1]
  have hdet : ∀ i, L ≤ i → i+1 < U → F.coeff i*F.coeff (i+2) ≤ F.coeff (i+1)^2 := by
    intro i hi hui
    have hh := central_lc_from_suppression hP hNew (fun j => (hS j).1) hLC hLR
      (k:=i+1) (by dsimp [L] at hi; omega) (by omega : i+1 < m)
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

def halfMask_wide_lowDegree (a c : ℕ) : Bool :=
  decide (61 ≤ a+2*c ∧
    448*(60*(a+c+1)+28)*3^a*19^c < 3*4^a*20^c)

theorem halfMask_sound_wide_lowDegree (a c : ℕ) (h : halfMask_wide_lowDegree a c=true) :
    61 ≤ a+2*c ∧
      448*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c < 3 := by
  unfold halfMask_wide_lowDegree at h
  obtain ⟨hm,hh⟩ := of_decide_eq_true h
  refine ⟨hm,?_⟩
  have hreal : 448*(60*((a:ℝ)+c+1)+28)*3^a*19^c < 3*4^a*20^c := by exact_mod_cast hh
  unfold halfAmplitude_lowDegree
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0 < (4:ℝ)^a*20^c)).2
  nlinarith only [hreal]

theorem halfAmplitude_scale_wide_lowDegree (a c : ℕ) (h : halfMask_wide_lowDegree a c=true) :
    (3*((a:ℝ)+c)+2)*halfAmplitude_lowDegree a c ≤ 1 := by
  have hh := (halfMask_sound_wide_lowDegree a c h).2
  have hnon := halfAmplitude_nonneg_lowDegree a c
  have hS : 0 ≤ (a:ℝ)+c := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (show 3*(3*((a:ℝ)+c)+2) ≤ 448*(60*((a:ℝ)+c+1)+28) by linarith) hnon
  nlinarith only [hh,h₁]


theorem scale_half_of_bound_lowDegree {a b c : ℕ} (hm : a+b+2*c     ≤     3*(a+c)+2)
    (hscale : (3*((a:ℝ)+c)+2)*halfAmplitude_lowDegree a c     ≤     1) :
    (a+b+2*c:ℝ)*halfAmplitude_lowDegree a c     ≤     1 := by
  have hm' : (a:ℝ)+b+2*c     ≤     3*((a:ℝ)+c)+2 := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right hm' (halfAmplitude_nonneg_lowDegree a c)).trans hscale


theorem halfAmplitude_extension_lowDegree (a c A C : ℕ) (ha : a    ≤    A+1) (hc : c    ≤    C) :
    halfAmplitude_lowDegree A C    ≤    (4/3:ℝ)*halfAmplitude_lowDegree a c := by
  have h₁ := pow_le_pow_of_le_one (show 0    ≤    (3/4:ℝ) by norm_num)
    (show (3/4:ℝ)    ≤    1 by norm_num) ha
  have h₂ := pow_le_pow_of_le_one (show 0    ≤    (19/20:ℝ) by norm_num)
    (show (19/20:ℝ)    ≤    1 by norm_num) hc
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [pow_succ] at h₃
  unfold halfAmplitude_lowDegree
  linarith only [h₃]


theorem analytic_half_small_b_wide_lowDegree (a b c : ℕ) (hm : 60 ≤ a+b+2*c)
    (hscale : (a+b+2*c:ℝ)*halfAmplitude_lowDegree a c ≤ 1) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  rw [omissionPoly_eq_reference]
  apply analytic_unimodal_half_wide_lowDegree (m:=a+b+2*c) hm (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (successful_bounded a b c) (successful_lc a b c) (successful_lr_reference a b c)
  · intro i hi
    rw [← omissionPoly_eq_reference]
    exact (actual_general_half_prefix a b c i (by omega)).le
  · intro i hi
    have hsupp := successful_suppression_half_lowDegree a b c i (by omega) hi
    have hmul := mul_le_mul_of_nonneg_left hsupp (show 0 ≤ (a+b+2*c:ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 (i))
    have hreal : (a+b+2*c:ℝ)*((successful a b c).coeff i:ℝ) ≤ ((reference a b c).coeff i:ℝ) := by
      nlinarith only [hmul,hmul']
    exact_mod_cast hreal
theorem uncorrected_half_prefix_wide_lowDegree (a b c i : ℕ) (hi : 2*(i+1) ≤ a+b+2*c) :
    (uncorrected a b c).coeff i < (uncorrected a b c).coeff (i+1) := by
  by_cases ha : 1 ≤ a
  · exact uncorrected_general_half_prefix a b c i ha hi
  have hP := (reference_rankBounds a b c).2 i
  have hp := reference_positive a b c i (by omega)
  have hstrict : (reference a b c).coeff i < (reference a b c).coeff (i+1) := by
    have hmargin : ((i:ℤ)+1) < ((a+b+2*c:ℕ):ℤ)-(i:ℤ) := by omega
    have hh := mul_lt_mul_of_pos_right hmargin hp
    exact lt_of_mul_lt_mul_left (hh.trans_le hP.1) (by omega : 0 ≤ (i:ℤ)+1)
  cases i with
  | zero =>
    rw [uncorrected_coeff_succ]
    have he : (uncorrected a b c).coeff 0=(reference a b c).coeff 0 := by simp [uncorrected]
    rw [he]
    linarith [switched_nonneg b c 0]
  | succ i =>
    rw [uncorrected_coeff_succ,uncorrected_coeff_succ]
    exact add_lt_add_of_lt_of_le hstrict (switched_half_prefix b c i (by omega))

theorem uncorrected_half_small_b_wide_lowDegree (a b c : ℕ) (hm : 60 ≤ a+b+2*c)
    (hscale : (a+b+2*c:ℝ)*halfAmplitude_lowDegree a c ≤ 1) :
    ∃ p, HasMode (uncorrected a b c).coeff p := by
  unfold uncorrected
  apply analytic_unimodal_half_wide_lowDegree (m:=a+b+2*c) hm (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (fun i => ⟨switched_nonneg b c i,switched_le_reference a b c i⟩)
    (switched_lc b c) (switched_lr_reference a b c)
  · intro i hi
    exact (uncorrected_half_prefix_wide_lowDegree a b c i (by omega)).le
  · intro i hi
    have hsupp := switched_suppression_half_lowDegree a b c i (by omega) hi
    have hmul := mul_le_mul_of_nonneg_left hsupp (show 0 ≤ (a+b+2*c:ℝ) by positivity)
    have hmul' := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 i)
    have hreal : (a+b+2*c:ℝ)*((switched b c).coeff i:ℝ) ≤ ((reference a b c).coeff i:ℝ) := by
      nlinarith only [hmul,hmul']
    exact_mod_cast hreal
theorem uncorrected_half_all_b_wide_lowDegree (a b c : ℕ) (hm : 60 ≤ a+2*c)
    (hscale : (3*((a:ℝ)+c)+2)*halfAmplitude_lowDegree a c ≤ 1) :
    ∃ p, HasMode (uncorrected a b c).coeff p :=
  uncorrected_unimodal_from_base a b c (uncorrected_half_small_b_wide_lowDegree a 0 c (by omega)
    (scale_half_of_bound_lowDegree (by omega) hscale))

theorem actual_half_all_b_wide_lowDegree (a b c : ℕ) (hm : 60 ≤ a+2*c)
    (hscale : (3*((a:ℝ)+c)+2)*halfAmplitude_lowDegree a c ≤ 1) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  by_cases ha : a=0
  · subst a
    by_cases hb : c+3 ≤ b
    · exact actual_unimodal_from_uncorrected b c hb (uncorrected_half_all_b_wide_lowDegree 0 b c hm hscale)
    · exact analytic_half_small_b_wide_lowDegree 0 b c (by omega) (scale_half_of_bound_lowDegree (by omega) hscale)
  · rw [actual_eq_uncorrected a b c ha]
    exact uncorrected_half_all_b_wide_lowDegree a b c hm hscale

theorem half_masked_unimodal_wide_lowDegree (a b c : ℕ) (h : halfMask_wide_lowDegree a c=true) :
    ∃ p, HasMode (omissionPoly a b c).coeff p :=
  actual_half_all_b_wide_lowDegree a b c (by have hh := (halfMask_sound_wide_lowDegree a c h).1; omega)
    (halfAmplitude_scale_wide_lowDegree a c h)


theorem halfScale_extension_wide_lowDegree (a c A C : ℕ) (h : halfMask_wide_lowDegree a c=true)
    (ha : a ≤ A+1) (hc : c ≤ C) (hs : A+C ≤ a+c+1) :
    (3*((A:ℝ)+C)+2)*halfAmplitude_lowDegree A C ≤ 1 := by
  have hmask := (halfMask_sound_wide_lowDegree a c h).2
  have hB := halfAmplitude_extension_lowDegree a c A C ha hc
  have hs' : (A:ℝ)+C ≤ (a:ℝ)+c+1 := by exact_mod_cast hs
  have hnon := halfAmplitude_nonneg_lowDegree A C
  have h₁ := mul_le_mul_of_nonneg_right (show 3*((A:ℝ)+C)+2 ≤ 3*((a:ℝ)+c+1)+2 by linarith) hnon
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*((a:ℝ)+c+1)+2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show (3:ℝ)*((4/3)*(3*((a:ℝ)+c+1)+2)) ≤ 448*(60*((a:ℝ)+c+1)+28) by linarith [show 0 ≤ (a:ℝ)+c by positivity])
    (halfAmplitude_nonneg_lowDegree a c)
  nlinarith only [hmask,h₁,h₂,h₃]

theorem candidate_band_half_weak_wide_lowDegree {m p M i : ℕ} (hm : 61 ≤ m)
    (hp₀ : m/2 ≤ p) (hp₁ : p ≤ (2*m+1)/3+1)
    (hM₀ : m-1 ≤ M) (hM₁ : M ≤ m+1) (hi₀ : p-2 ≤ i) (hi₁ : i ≤ p+2) :
    9*M ≤ 20*i ∧ 4*i ≤ 3*M := by omega

theorem half_budget_wide_lowDegree (a c A C m M : ℕ) (hm : 0 < m)
    (ha : a ≤ A+1) (hc : c ≤ C) (hs : A+C ≤ a+c+1) (hM : m ≤ M) :
    (60*((A:ℝ)+C)+28)*halfAmplitude_lowDegree A C/(M:ℝ) ≤ 
      (4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c/(m:ℝ) := by
  have hB := halfAmplitude_extension_lowDegree a c A C ha hc
  have hs' : (A:ℝ)+C ≤ (a:ℝ)+c+1 := by exact_mod_cast hs
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM' : (m:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have h₁ := mul_le_mul (show 60*((A:ℝ)+C)+28 ≤ 60*((a:ℝ)+c+1)+28 by linarith)
    hB (halfAmplitude_nonneg_lowDegree A C) (by positivity)
  have h₂ : (60*((A:ℝ)+C)+28)*halfAmplitude_lowDegree A C ≤ 
    (4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c := by
    nlinarith only [h₁]
  calc
    _ ≤ ((4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c)/(M:ℝ) :=
      div_le_div_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by have h := halfAmplitude_nonneg_lowDegree a c; positivity) hm' hM'

theorem half_budget_margin_wide_lowDegree (a c m : ℕ) (h : halfMask_wide_lowDegree a c=true) (hm : 0 < m) :
    2*((4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c/(m:ℝ)) < 1/(56*(m:ℝ)) := by
  have hh := (halfMask_sound_wide_lowDegree a c h).2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hm' (by positivity : 0 < 56*(m:ℝ))).2
  have hmarg : 2*(4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c*56 < 1 := by
    nlinarith only [hh]
  have ht := mul_lt_mul_of_pos_right hmarg hm'
  nlinarith only [ht]


theorem actual_step_via_half_reference_wide_lowDegree
    (a b c A B C p q : ℕ)
    (hmask : halfMask_wide_lowDegree a c=true) (ha : a ≤ A+1) (hc : c ≤ C)
    (hS₁ : A+C ≤ a+c+1) (hTargetBase : 60 ≤ A+2*C)
    (hM₀ : a+b+2*c ≤ A+B+2*C) (hM₁ : A+B+2*C ≤ a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (hlower : 1/(56*((a+b+2*c:ℕ):ℝ)) ≤ 
      (logCoeff (reference A B C) p-logCoeff (reference A B C) (p-1))-
      (logCoeff (reference a b c) p-logCoeff (reference a b c) (p-1)))
    (hupper : 1/(56*((a+b+2*c:ℕ):ℝ)) ≤ 
      (logCoeff (reference a b c) (p+1)-logCoeff (reference a b c) p)-
      (logCoeff (reference A B C) (p+2)-logCoeff (reference A B C) (p+1))) :
    p ≤ q ∧ q ≤ p+1 := by
  let m := a+b+2*c
  let M := A+B+2*C
  let s := a+c
  let S := A+C
  let E := (4/3:ℝ)*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c/(m:ℝ)
  have hm0 := (halfMask_sound_wide_lowDegree a c hmask).1
  have hband := actual_firstMode_band a b c p hp
  have hhalf := actual_firstMode_general_half a b c p hp
  have hm : 61 ≤ m := by omega
  have hpp : 3 < p := by omega
  have hp1 : p-1+1=p := by omega
  have hp2 : 0 < p-1 := by omega
  have hMp : p+2 ≤ M := by omega
  have hmp : p+2 ≤ m := by omega
  have hcentral : ∀ k, p-2 ≤ k → k ≤ p+2 → 9*m ≤ 20*k ∧ 4*k ≤ 3*m :=
    fun k h₀ h₁ => candidate_band_half_weak_wide_lowDegree hm hhalf hband.2 (by omega) (by omega) h₀ h₁
  have hcentral' : ∀ k, p-2 ≤ k → k ≤ p+2 → 9*M ≤ 20*k ∧ 4*k ≤ 3*M :=
    fun k h₀ h₁ => candidate_band_half_weak_wide_lowDegree hm hhalf hband.2 (by omega) (by omega) h₀ h₁
  have hE : 2*E < 1/(56*(m:ℝ)) := half_budget_margin_wide_lowDegree a c m hmask (by omega)
  have hE' : E+E < 1/(56*(m:ℝ)) := by linarith only [hE]
  have hbudget : ∀ i, p-1 ≤ i → i ≤ p+1 →
      |logCorrection a b c (i+1)-logCorrection a b c i| ≤ E := by
    intro i hi hi'
    have h := logCorrection_slope_half_wide_lowDegree a b c i (by omega) (by omega)
      (hcentral (i-1) (by omega) (by omega)).1
      (hcentral (i+1) (by omega) (by omega)).2
    have hb := half_budget_wide_lowDegree a c a c m m (by omega) (by omega) (by omega) (by omega) (by omega)
    exact h.trans (by simpa [E,m,s] using hb)
  have hbudget' : ∀ i, p-1 ≤ i → i ≤ p+1 →
      |logCorrection A B C (i+1)-logCorrection A B C i| ≤ E := by
    intro i hi hi'
    have h := logCorrection_slope_half_wide_lowDegree A B C i (by omega) (by omega)
      (hcentral' (i-1) (by omega) (by omega)).1
      (hcentral' (i+1) (by omega) (by omega)).2
    have hb := half_budget_wide_lowDegree a c A C m M (by omega) ha hc hS₁ (by omega)
    exact h.trans (by simpa [E,m,s,M,S] using hb)
  have h₁ := hbudget (p-1) (by omega) (by omega)
  have h₂ := hbudget' (p-1) (by omega) (by omega)
  rw [hp1] at h₁ h₂
  have h₃ := hbudget p (by omega) (by omega)
  have h₄ := hbudget' (p+1) (by omega) (by omega)
  have hlo := Analytic.margin_survives hlower h₂ h₁ hE'
  have hhi := Analytic.margin_survives hupper h₃ h₄ hE'
  have hfact : ∀ i, 0 < i → i ≤ m →
      logCoeff (omissionPoly a b c) i=logCoeff (reference a b c) i+logCorrection a b c i :=
    fun i hi hdeg => actual_log_factor a b c i hi hdeg
  have hfact' : ∀ i, 0 < i → i ≤ M →
      logCoeff (omissionPoly A B C) i=logCoeff (reference A B C) i+logCorrection A B C i :=
    fun i hi hdeg => actual_log_factor A B C i hi hdeg
  have hpre : logCoeff (omissionPoly a b c) (p-1) ≤ logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p-1) (by omega)) (hp.1 _)
  have hpost : logCoeff (omissionPoly a b c) (p+1) ≤ logCoeff (omissionPoly a b c) p :=
    logCoeff_mono_of_pos (actual_positive a b c (p+1) (by omega)) (hp.1 _)
  rw [hfact _ (by omega) (by omega),hfact _ (by omega) (by omega)] at hpre hpost
  have hleft : logCoeff (omissionPoly A B C) (p-1) < logCoeff (omissionPoly A B C) p := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hlo,hpre]
  have hright : logCoeff (omissionPoly A B C) (p+2) < logCoeff (omissionPoly A B C) (p+1) := by
    rw [hfact' _ (by omega) (by omega),hfact' _ (by omega) (by omega)]
    linarith only [hhi,hpost]
  obtain ⟨q',hq'⟩ := actual_half_all_b_wide_lowDegree A B C hTargetBase (halfScale_extension_wide_lowDegree a c A C hmask ha hc hS₁)
  have hqm := firstMode_hasMode hq' hq
  exact strict_adjacent_mode_step (by omega) hqm
    (coeff_lt_of_logCoeff_lt (actual_positive A B C p (by omega)) hleft)
    (coeff_lt_of_logCoeff_lt (actual_positive A B C (p+1) (by omega)) hright)


theorem add_half_extension_step_wide_lowDegree (a b c A B C p q : ℕ)
    (hmask : halfMask_wide_lowDegree a c=true) (ha : a ≤ A+1) (hc : c ≤ C)
    (hS₁ : A+C ≤ a+c+1) (hTargetBase : 60 ≤ A+2*C)
    (hM₀ : a+b+2*c ≤ A+B+2*C) (hM₁ : A+B+2*C ≤ a+b+2*c+1)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q)
    (href : reference A B C = reference a b c*low) : p ≤ q ∧ q ≤ p+1 := by
  let m := a+b+2*c
  have hm0 := (halfMask_sound_wide_lowDegree a c hmask).1
  have hm : 61 ≤ m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hhalf := actual_firstMode_general_half a b c p hp
  have hcentral : ∀ i, p-2 ≤ i → i ≤ p+2 → 9*m ≤ 20*i ∧ 4*i ≤ 3*m :=
    fun i hi hi' => candidate_band_half_weak_wide_lowDegree hm hhalf hpband.2 (by omega) (by omega) hi hi'
  have h₁ := add_ref_lower_margin_wide_lowDegree (a+c) (b+c) (p-1) (by omega)
    (by have hh := (hcentral (p-1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral p (by omega) (by omega)).2; omega)
  have h₂ := add_ref_upper_margin_wide_lowDegree (a+c) (b+c) (p+1) (by omega)
    (by have hh := (hcentral (p+1) (by omega) (by omega)).1; omega)
    (by have hh := (hcentral (p+2) (by omega) (by omega)).2; omega)
  have hw : weighted (a+c) (b+c)=reference a b c := rfl
  rw [hw,← href,show p-1+1=p by omega,show a+c+(b+c)=m by omega] at h₁
  rw [hw,← href,show p+1-1=p by omega,show a+c+(b+c)=m by omega] at h₂
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1/(56*(m:ℝ)) ≤ 1/(8*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(56*(m:ℝ)) ≤ 1/(24*(m:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_half_reference_wide_lowDegree a b c A B C p q hmask ha hc hS₁ hTargetBase hM₀ hM₁ hp hq
    (hm₁.trans h₁) (hm₂.trans h₂)


theorem half_masked_step_add1_wide_lowDegree (a b c p q : ℕ) (hmask : halfMask_wide_lowDegree a c=true)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  have hm0 := (halfMask_sound_wide_lowDegree a c hmask).1
  apply add_half_extension_step_wide_lowDegree a b c (a+1) b c p q hmask (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show a+1+c=a+c+1 by omega,pow_succ]
  ring


theorem half_masked_step_extend2_wide_lowDegree (a b c p q : ℕ) (hmask : halfMask_wide_lowDegree a c=true) (hb : 0 < b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  have hm0 := (halfMask_sound_wide_lowDegree a c hmask).1
  apply add_half_extension_step_wide_lowDegree a b c a (b-1) (c+1) p q hmask (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq
  unfold reference
  rw [show b-1+(c+1)=b+c by omega,show a+(c+1)=a+c+1 by omega,pow_succ]
  ring


theorem half_masked_step_extend1_wide_lowDegree (a b c p q : ℕ) (hmask : halfMask_wide_lowDegree a c=true) (ha : 0 < a)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  let m := a+b+2*c
  let M := m-1
  have hm0 := (halfMask_sound_wide_lowDegree a c hmask).1
  have hm : 61 ≤ m := by omega
  have hpband := actual_firstMode_band a b c p hp
  have hhalf := actual_firstMode_general_half a b c p hp
  have hcentral : ∀ i, p-2 ≤ i → i ≤ p+2 → 9*M ≤ 20*i ∧ 4*i ≤ 3*M :=
    fun i hi hi' => candidate_band_half_weak_wide_lowDegree hm hhalf hpband.2 (by omega) (by omega) hi hi'
  let q₀ := a+c-1
  let p₀ := b+c
  have hdeg : q₀+p₀=M := by omega
  have h₁ := replace_ref_lower_margin_wide_lowDegree q₀ p₀ (p-1) (by omega)
    (by rw [hdeg]; have hh := (hcentral (p-1) (by omega) (by omega)).1; omega)
    (by rw [hdeg]; have hh := (hcentral p (by omega) (by omega)).2; omega)
  have h₂ := replace_ref_upper_margin_wide_lowDegree q₀ p₀ (p+1) (by omega)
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
  have hm₁ : 1/(56*(m:ℝ)) ≤ 1/(56*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hm₂ : 1/(56*(m:ℝ)) ≤ 1/(42*(M:ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact actual_step_via_half_reference_wide_lowDegree a b c (a-1) (b+1) c p q hmask
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp hq (hm₁.trans h₁) (hm₂.trans h₂)


theorem halfMask_complete_wide_lowDegree (a c : ℕ) (hm : 61 ≤ a+2*c)
    (h : 448*(60*((a:ℝ)+c+1)+28)*halfAmplitude_lowDegree a c < 3) : halfMask_wide_lowDegree a c=true := by
  unfold halfMask_wide_lowDegree
  apply decide_eq_true
  refine ⟨hm,?_⟩
  unfold halfAmplitude_lowDegree at h
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc] at h
  have hh := (div_lt_iff₀ (by positivity : 0 < (4:ℝ)^a*20^c)).mp h
  have hreal : 448*(60*((a:ℝ)+c+1)+28)*3^a*19^c < 3*4^a*20^c := by nlinarith only [hh]
  exact_mod_cast hreal

theorem halfMask_add_a_wide_lowDegree (a c : ℕ) (h : halfMask_wide_lowDegree a c=true) :
    halfMask_wide_lowDegree (a+1) c=true := by
  obtain ⟨hm,hh⟩ := halfMask_sound_wide_lowDegree a c h
  have hs : (30:ℝ) ≤ (a:ℝ)+c := by exact_mod_cast (show 30 ≤ a+c by omega)
  apply halfMask_complete_wide_lowDegree (a+1) c (by omega)
  have he : halfAmplitude_lowDegree (a+1) c=(3/4:ℝ)*halfAmplitude_lowDegree a c := by
    unfold halfAmplitude_lowDegree; rw [pow_succ]; ring
  rw [he]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right
    (show 448*(60*((a:ℝ)+1+c+1)+28)*(3/4:ℝ) ≤ 448*(60*((a:ℝ)+c+1)+28) by linarith)
    (halfAmplitude_nonneg_lowDegree a c)
  nlinarith only [hh,h₁]

theorem halfMask_add_c_wide_lowDegree (a c : ℕ) (h : halfMask_wide_lowDegree a c=true) :
    halfMask_wide_lowDegree a (c+1)=true := by
  obtain ⟨hm,hh⟩ := halfMask_sound_wide_lowDegree a c h
  have hs : (30:ℝ) ≤ (a:ℝ)+c := by exact_mod_cast (show 30 ≤ a+c by omega)
  apply halfMask_complete_wide_lowDegree a (c+1) (by omega)
  have he : halfAmplitude_lowDegree a (c+1)=(19/20:ℝ)*halfAmplitude_lowDegree a c := by
    unfold halfAmplitude_lowDegree; rw [pow_succ]; ring
  rw [he]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right
    (show 448*(60*((a:ℝ)+((c:ℝ)+1)+1)+28)*(19/20:ℝ) ≤ 448*(60*((a:ℝ)+c+1)+28) by linarith)
    (halfAmplitude_nonneg_lowDegree a c)
  nlinarith only [hh,h₁]

theorem halfMask_mono_a_wide_lowDegree {a A c : ℕ} (ha : a ≤ A) (h : halfMask_wide_lowDegree a c=true) :
    halfMask_wide_lowDegree A c=true := by
  induction A,ha using Nat.le_induction with
  | base => exact h
  | succ A ha ih => exact halfMask_add_a_wide_lowDegree A c ih

theorem halfMask_mono_c_wide_lowDegree {a c C : ℕ} (hc : c ≤ C) (h : halfMask_wide_lowDegree a c=true) :
    halfMask_wide_lowDegree a C=true := by
  induction C,hc using Nat.le_induction with
  | base => exact h
  | succ C hc ih => exact halfMask_add_c_wide_lowDegree a C ih

end ShortSpider
