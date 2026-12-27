import ShortSpider.StrongMask
import ShortSpider.GeneralWideHalfMask

namespace ShortSpider
open Polynomial

namespace Exact

def maskedBaseCase_wide (a c : ℕ) : Bool := halfMask_wide a c || linearBaseCase a c
def maskedCorrectionCase_wide (b c : ℕ) : Bool :=
  decide (181 ≤ c) || linearCorrectionCase b c

def maskedRow_wide (bound c : ℕ) : Bool :=
  (List.range (bound-c)).all (fun a => maskedBaseCase_wide a c) &&
  (List.range (c+5)).all (fun b => maskedCorrectionCase_wide b c)

def maskedBridge_wide (bound : ℕ) : Bool := (List.range bound).all (maskedRow_wide bound)

theorem maskedBridge_sound_wide {bound : ℕ} (h : maskedBridge_wide bound=true) :
    (∀ a c, a+c < bound → halfMask_wide a c=false → baseCaseFast a c=true) ∧
    (∀ b c, c < bound → b < c+5 →
      correctionCaseFast b c=true) := by
  unfold maskedBridge_wide at h
  constructor
  · intro a c hac hm
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
    unfold maskedRow_wide at hr
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).1 a (List.mem_range.mpr (by omega))
    unfold maskedBaseCase_wide at hh
    rw [hm,Bool.false_or,linearBaseCase_eq] at hh
    exact hh
  · intro b c hc hb
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr hc)
    unfold maskedRow_wide at hr
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).2 b (List.mem_range.mpr hb)
    unfold maskedCorrectionCase_wide at hh
    by_cases hhigh : 181 ≤ c
    · exact highCorrectionCase b c hhigh
    · simpa [hhigh,linearCorrectionCase_eq] using hh

end Exact

theorem uncorrected_hasMode_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true) (a b c : ℕ) :
    ∃ p, HasMode (uncorrected a b c).coeff p := by
  by_cases hm : halfMask_wide a c=true
  · exact uncorrected_half_all_b_wide a b c (by have h := (halfMask_sound_wide a c hm).1; omega)
      (halfAmplitude_scale_wide a c hm)
  · by_cases hs : 539 ≤ a+c
    · exact uncorrected_unimodal_large a b c hs
    · have hf : halfMask_wide a c=false := Bool.eq_false_iff.mpr hm
      exact uncorrected_unimodal_from_base a b c
        (baseFast_hasMode a c ((Exact.maskedBridge_sound_wide hbridge).1 a c (by omega) hf))

theorem actual_hasMode_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true) (a b c : ℕ) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  by_cases hm : halfMask_wide a c=true
  · exact half_masked_unimodal_wide a b c hm
  · by_cases hs : 539 ≤ a+c
    · exact actual_unimodal_large a b c hs
    · have hu := uncorrected_hasMode_of_masked_wide hbridge a b c
      by_cases ha : a=0
      · subst a
        by_cases hb : c+3 ≤ b
        · exact actual_unimodal_from_uncorrected b c hb hu
        · have hf : halfMask_wide 0 c=false := Bool.eq_false_iff.mpr hm
          have hh := (Exact.maskedBridge_sound_wide hbridge).2 b c (by omega) (by omega)
          unfold Exact.correctionCaseFast at hh
          simp only [Bool.and_eq_true_iff] at hh
          obtain ⟨p,_,hp,_,_,_,_⟩ := Exact.correctedPairFast_sound hh.1.1
          refine ⟨p,?_⟩
          have he : Exact.get (Exact.spiderCoeffs 0 b c)=(omissionPoly 0 b c).coeff :=
            funext (Exact.represents_spider 0 b c)
          rwa [← he]
      · rw [actual_eq_uncorrected a b c ha]
        exact hu


theorem small_step_via_lr_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c A B C p q : ℕ) (hpair : UncorrectedPair a b c A B C)
    (hcase : a≠0 ∨ c+3  ≤  b) (hcase' : A≠0 ∨ C+3  ≤  B)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  obtain ⟨u,hu⟩ := uncorrected_hasMode_of_masked_wide hbridge a b c
  obtain ⟨v,hv⟩ := uncorrected_hasMode_of_masked_wide hbridge A B C
  obtain ⟨i,hi⟩ := firstMode_exists hu
  obtain ⟨j,hj⟩ := firstMode_exists hv
  have he := firstMode_agrees_uncorrected a b c p i hcase hp hi
  have he' := firstMode_agrees_uncorrected A B C q j hcase' hq hj
  rw [he,he']
  have hip : 0  <  (uncorrected a b c).coeff i :=
    (uncorrected_positive a b c 0 (by omega)).trans_le (hi.1 0)
  have hjp : 0  <  (uncorrected A B C).coeff j :=
    (uncorrected_positive A B C 0 (by omega)).trans_le (hj.1 0)
  exact lr_mode_sandwich hi hj (uncorrected_nonneg _ _ _) (uncorrected_nonneg _ _ _) hip hjp hpair.1 hpair.2


theorem small_step_add1_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ) (hs : a+c < 540) (hm : halfMask_wide a c=false)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hsmall : a=0 ∧ b  <  c+5
  · obtain ⟨rfl,hb⟩ := hsmall
    have hh := (Exact.maskedBridge_sound_wide hbridge).2 b c (by omega) hb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    exact correctedFast_step 0 b c 1 b c p q hh.1.1 hp hq
  · have hbase := baseFast_add1_pair ((Exact.maskedBridge_sound_wide hbridge).1 a c hs hm)
    have hlift := uncorrected_pair_lift hbase b
    simp only [zero_add] at hlift
    exact small_step_via_lr_masked_wide hbridge a b c (a+1) b c p q hlift
      (by omega) (by omega) hp hq


theorem small_step_extend1_masked_nonexception_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ) (hs : a+c < 540) (hm : halfMask_wide a c=false) (ha : 0  <  a)
    (he : ¬ (c=0 ∧ (a=3 ∨ a=4)))
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hsmall : a=1 ∧ b  <  c+5
  · obtain ⟨rfl,hb⟩ := hsmall
    have hh := (Exact.maskedBridge_sound_wide hbridge).2 b c (by omega) hb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    exact correctedFast_step 1 b c 0 (b+1) c p q hh.1.2 hp hq
  · have hbase := baseFast_extend1_pair ((Exact.maskedBridge_sound_wide hbridge).1 a c hs hm) ha he
    have hlift := uncorrected_pair_lift hbase b
    simp only [zero_add,show 1+b=b+1 by omega] at hlift
    exact small_step_via_lr_masked_wide hbridge a b c (a-1) (b+1) c p q hlift
      (Or.inl (by omega)) (by omega) hp hq


theorem small_step_extend2_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ) (hs : a+c < 540) (hm : halfMask_wide a c=false) (hb : 0  <  b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hsmall : a=0 ∧ b  <  c+5
  · obtain ⟨rfl,hbb⟩ := hsmall
    have hh := (Exact.maskedBridge_sound_wide hbridge).2 b c (by omega) hbb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    have h := hh.2
    rw [if_pos hb] at h
    exact correctedFast_step 0 b c 0 (b-1) (c+1) p q h hp hq
  · have hbase := baseFast_extend2_pair ((Exact.maskedBridge_sound_wide hbridge).1 a c hs hm)
    have hlift := uncorrected_pair_lift hbase (b-1)
    simp only [zero_add,show 1+(b-1)=b by omega] at hlift
    exact small_step_via_lr_masked_wide hbridge a b c a (b-1) (c+1) p q hlift
      (by omega) (by omega) hp hq


theorem exception_step_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b p q : ℕ) (ha : a=3 ∨ a=4)
    (hp : FirstMode (omissionPoly a b 0).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) 0).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hb : b  <  30
  · exact correctedFast_step a b 0 (a-1) (b+1) 0 p q (exceptionSmall_pair a b ha hb) hp hq
  · obtain ⟨p',hp'⟩ := actual_hasMode_of_masked_wide hbridge a b 0
    obtain ⟨q',hq'⟩ := actual_hasMode_of_masked_wide hbridge (a-1) (b+1) 0
    have hpm := firstMode_hasMode hp' hp
    have hqm := firstMode_hasMode hq' hq
    let u := (b-30)/3
    let r := (b-30)%3
    have hr : r  <  3 := Nat.mod_lt _ (by decide)
    have hb' : b=3*u+30+r := by dsimp [u,r]; omega
    have hr' : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases ha with rfl | rfl
    · rcases hr' with hr | hr | hr
      · have he : b=3*u+30 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_0_f_mode u p hpm
        have h₂ := exception_3_0_g_mode u q hqm
        omega
      · have he : b=3*u+31 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_1_f_mode u p hpm
        have h₂ := exception_3_1_g_mode u q hqm
        omega
      · have he : b=3*u+32 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_3_2_f_mode u p hpm
        have h₂ := exception_3_2_g_mode u q hqm
        omega
    · rcases hr' with hr | hr | hr
      · have he : b=3*u+30 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_0_f_mode u p hpm
        have h₂ := exception_4_0_g_mode u q hqm
        omega
      · have he : b=3*u+31 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_1_f_mode u p hpm
        have h₂ := exception_4_1_g_mode u q hqm
        omega
      · have he : b=3*u+32 := by omega
        rw [he] at hpm hqm
        have h₁ := exception_4_2_f_mode u p hpm
        have h₂ := exception_4_2_g_mode u q hqm
        omega

theorem unimodal_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true) (a b c : ℕ) :
    ∃ p, ShortSpider_hasMode (ShortSpider_coeff a b c) p :=
  actual_mode_to_selected a b c (actual_hasMode_of_masked_wide hbridge a b c)

theorem actual_step_add1_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hs : 540  ≤  a+c
  · exact large_step_add1 a b c p q hs hp hq
  · by_cases hm : halfMask_wide a c=true
    · exact half_masked_step_add1_wide a b c p q hm hp hq
    · exact small_step_add1_masked_wide hbridge a b c p q (by omega) (Bool.eq_false_iff.mpr hm) hp hq

theorem actual_step_extend1_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ) (ha : 0  <  a)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hs : 540  ≤  a+c
  · exact large_step_extend1 a b c p q hs ha hp hq
  · by_cases hm : halfMask_wide a c=true
    · exact half_masked_step_extend1_wide a b c p q hm ha hp hq
    · by_cases he : c=0 ∧ (a=3 ∨ a=4)
      · obtain ⟨rfl,ha'⟩ := he
        exact exception_step_masked_wide hbridge a b p q ha' hp hq
      · exact small_step_extend1_masked_nonexception_wide hbridge a b c p q (by omega) (Bool.eq_false_iff.mpr hm) ha he hp hq

theorem actual_step_extend2_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c p q : ℕ) (hb : 0  <  b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p  ≤  q ∧ q  ≤  p+1 := by
  by_cases hs : 540  ≤  a+c
  · exact large_step_extend2 a b c p q hs hb hp hq
  · by_cases hm : halfMask_wide a c=true
    · exact half_masked_step_extend2_wide a b c p q hm hb hp hq
    · exact small_step_extend2_masked_wide hbridge a b c p q (by omega) (Bool.eq_false_iff.mpr hm) hb hp hq

theorem selectedStep_of_actual_masked_wide (hbridge : Exact.maskedBridge_wide 540=true)
    (a b c A B C : ℕ) (ho : order A B C=order a b c+1)
    (hstep : ∀ p q,
      FirstMode (omissionPoly a b c).coeff p →
      FirstMode (omissionPoly A B C).coeff q → p  ≤  q ∧ q  ≤  p+1) :
    ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff A B C) := by
  obtain ⟨p,hp⟩ := actual_hasMode_of_masked_wide hbridge a b c
  obtain ⟨q,hq⟩ := actual_hasMode_of_masked_wide hbridge A B C
  obtain ⟨i,hi⟩ := firstMode_exists hp
  obtain ⟨j,hj⟩ := firstMode_exists hq
  exact actual_step_to_selected a b c A B C i j ho (firstMode_hasMode hp hi)
    (firstMode_hasMode hq hj) hi hj (hstep i j hi hj)

/-- This is precisely the Prove2Me adjacent-mode milestone, with an
explicit, not assumed, finite bridge premise. -/
theorem adjacentModes_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true) :
    ∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1)) := by
  intro a b c
  constructor
  · exact selectedStep_of_actual_masked_wide hbridge a b c (a+1) b c
      (by unfold order; omega) (actual_step_add1_of_masked_wide hbridge a b c)
  · constructor
    · apply selectedStep_of_actual_masked_wide hbridge (a+1) b c a (b+1) c
        (by unfold order; omega)
      intro p q hp hq
      exact actual_step_extend1_of_masked_wide hbridge (a+1) b c p q (by omega) hp
        (by simpa using hq)
    · apply selectedStep_of_actual_masked_wide hbridge a (b+1) c a b (c+1)
        (by unfold order; omega)
      intro p q hp hq
      exact actual_step_extend2_of_masked_wide hbridge a (b+1) c p q (by omega) hp
        (by simpa using hq)

/-- Complete combined goal modulo a single concrete kernel-computable
boolean equality. No mathematical lemma is left as an axiom. -/
theorem conjecture37_of_masked_wide (hbridge : Exact.maskedBridge_wide 540=true) :
    (∀ a b c : ℕ, ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m) ∧
    (∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1))) :=
  ⟨unimodal_of_masked_wide hbridge,adjacentModes_of_masked_wide hbridge⟩

end ShortSpider
