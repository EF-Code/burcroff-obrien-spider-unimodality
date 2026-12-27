import ShortSpider.CheckerComplete

namespace ShortSpider
open Polynomial

theorem correctedPairFast_of_actual_modes (a b c A B C : ℕ)
    (hp : ∃ p, HasMode (omissionPoly a b c).coeff p)
    (hq : ∃ q, HasMode (omissionPoly A B C).coeff q)
    (hstep : ∀ p q, FirstMode (omissionPoly a b c).coeff p →
      FirstMode (omissionPoly A B C).coeff q → p  ≤  q ∧ q  ≤  p+1) :
    Exact.correctedPairFast (Exact.spiderCoeffs a b c) (Exact.spiderCoeffs A B C)=true := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  obtain ⟨i,hi⟩ := firstMode_exists hp
  obtain ⟨j,hj⟩ := firstMode_exists hq
  have hposi : 0  <  (omissionPoly a b c).coeff i :=
    (actual_positive a b c 0 (by omega)).trans_le (hi.1 0)
  have hposj : 0  <  (omissionPoly A B C).coeff j :=
    (actual_positive A B C 0 (by omega)).trans_le (hj.1 0)
  have he : Exact.get (Exact.spiderCoeffs a b c)=(omissionPoly a b c).coeff :=
    funext (Exact.represents_spider a b c)
  have he' : Exact.get (Exact.spiderCoeffs A B C)=(omissionPoly A B C).coeff :=
    funext (Exact.represents_spider A B C)
  apply Exact.correctedPairFast_complete _ _ i j
  · rw [he]; exact firstMode_hasMode hp hi
  · rw [he']; exact firstMode_hasMode hq hj
  · rw [he]; exact hi
  · rw [he']; exact hj
  · rwa [he]
  · rwa [he']
  · exact hstep i j hi hj

theorem halfMask_correctionCase (b c : ℕ) (h0 : halfMask 0 c=true) (h1 : halfMask 1 c=true) :
    Exact.correctionCaseFast b c=true := by
  have hm0 := half_masked_unimodal 0 b c (by omega) h0
  have hm1 := half_masked_unimodal 1 b c (by omega) h1
  have hm2 := half_masked_unimodal 0 (b+1) c (by omega) h0
  have hpair1 := correctedPairFast_of_actual_modes 0 b c 1 b c hm0 hm1
    (fun p q hp hq=>half_masked_step_add1 0 b c p q (by omega) h0 hp hq)
  have hpair2 := correctedPairFast_of_actual_modes 1 b c 0 (b+1) c hm1 hm2
    (fun p q hp hq=>half_masked_step_extend1 1 b c p q (by omega) h1 (by omega) hp (by simpa using hq))
  unfold Exact.correctionCaseFast
  rw [hpair1,hpair2]
  by_cases hb : 0  <  b
  · have h0' := halfMask_add_c 0 c h0
    have hm3 := half_masked_unimodal 0 (b-1) (c+1) (by omega) h0'
    have hpair3 := correctedPairFast_of_actual_modes 0 b c 0 (b-1) (c+1) hm0 hm3
      (fun p q hp hq=>half_masked_step_extend2 0 b c p q (by omega) h0 hb hp hq)
    simp [hb,hpair3]
  · simp [hb]

namespace Exact

def strongCorrectionMask (c : ℕ) : Bool :=
  (tightMask 0 c && tightMask 1 c) || (halfMask 0 c && halfMask 1 c)

def strongCorrectionCase (b c : ℕ) : Bool :=
  strongCorrectionMask c || linearCorrectionCase b c

def strongMaskedRow (bound c : ℕ) : Bool :=
  (List.range (bound-c)).all (fun a=>maskedBaseCase a c) &&
  (List.range (c+5)).all (fun b=>strongCorrectionCase b c)

def strongMaskedBridge (bound : ℕ) : Bool := (List.range bound).all (strongMaskedRow bound)

theorem strongCorrectionCase_to_masked (b c : ℕ) (h : strongCorrectionCase b c=true) :
    maskedCorrectionCase b c=true := by
  unfold strongCorrectionCase strongCorrectionMask at h
  simp only [Bool.or_eq_true_iff,Bool.and_eq_true_iff] at h
  rcases h with (h|h)|h
  · simp [maskedCorrectionCase,h.1,h.2]
  · have hh := halfMask_correctionCase b c h.1 h.2
    simp [maskedCorrectionCase,linearCorrectionCase_eq,hh]
  · simp [maskedCorrectionCase,h]

theorem strongMaskedBridge_to_masked {bound : ℕ} (h : strongMaskedBridge bound=true) :
    maskedBridge bound=true := by
  unfold strongMaskedBridge maskedBridge at *
  apply List.all_eq_true.mpr
  intro c hc
  have hh := List.all_eq_true.mp h c hc
  unfold strongMaskedRow at hh
  unfold maskedRow
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hh).1,?_⟩
  apply List.all_eq_true.mpr
  intro b hb
  exact strongCorrectionCase_to_masked b c (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 b hb)

theorem strongMaskedRow_of_prefix (bound c cut : ℕ)
    (hmask : cut=bound-c ∨ tightMask cut c=true)
    (hbase : ∀ block  <  chunkCount cut, baseChunk (c+cut) c block=true)
    (hcorr : strongCorrectionMask c=true ∨
      ∀ block  <  chunkCount (c+5), correctionChunk c block=true) :
    strongMaskedRow bound c=true := by
  have hbaseAll : (List.range cut).all (fun a => linearBaseCase a c)=true := by
    apply (chunkedAll_eq_true _ _).mp
    apply List.all_eq_true.mpr
    intro block hb
    have hh := hbase block (List.mem_range.mp hb)
    unfold baseChunk at hh
    rwa [show c+cut-c=cut by omega] at hh
  unfold strongMaskedRow
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range.mp ha
    by_cases hi : a  <  cut
    · have hh := List.all_eq_true.mp hbaseAll a (List.mem_range.mpr hi)
      simp [maskedBaseCase,hh]
    · have ht := hmask.resolve_left (by omega)
      have hm := tightMask_mono_a (show cut  ≤  a by omega) ht
      simp [maskedBaseCase,hm]
  · apply List.all_eq_true.mpr
    intro b hb
    rcases hcorr with hm | hcorr
    · simp [strongCorrectionCase,hm]
    · have hcorrAll : (List.range (c+5)).all (fun b=>linearCorrectionCase b c)=true := by
        apply (chunkedAll_eq_true _ _).mp
        apply List.all_eq_true.mpr
        intro block hblock
        exact hcorr block (List.mem_range.mp hblock)
      have hh := List.all_eq_true.mp hcorrAll b hb
      simp [strongCorrectionCase,hh]

theorem strongMaskedBridge_of_rows (bound : ℕ)
    (h : ∀ c  <  bound, strongMaskedRow bound c=true) : strongMaskedBridge bound=true := by
  unfold strongMaskedBridge
  apply List.all_eq_true.mpr
  intro c hc
  exact h c (List.mem_range.mp hc)

set_option maxHeartbeats 0 in
theorem halfMask0_181 : halfMask 0 181=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tightMask0_510 : tightMask 0 510=true := by decide +kernel

theorem highCorrectionCase (b c : ℕ) (hc : 181 ≤ c) : correctionCaseFast b c=true := by
  have h0 := halfMask_mono_c hc halfMask0_181
  have h1 := halfMask_add_a 0 c h0
  exact halfMask_correctionCase b c h0 h1

theorem strongCorrectionMask_high (c : ℕ) (hc : 181 ≤ c) :
    strongCorrectionMask c=true := by
  have h0 := halfMask_mono_c hc halfMask0_181
  have h1 := halfMask_add_a 0 c h0
  simp [strongCorrectionMask,h0,h1]

/-- All high rows require no finite polynomial determinant checks:
the two exact cutoff certificates and analytic monotonicity suffice. -/
theorem strongMaskedRow_high (bound c : ℕ) (hc : 510 ≤ c) :
    strongMaskedRow bound c=true := by
  apply strongMaskedRow_of_prefix bound c 0
  · exact Or.inr (tightMask_mono_c hc tightMask0_510)
  · intro block hb
    unfold chunkCount at hb
    omega
  · exact Or.inl (strongCorrectionMask_high c (by omega))

theorem strongMaskedBridge_of_low_rows
    (h : ∀ c < 510, strongMaskedRow 540 c=true) : strongMaskedBridge 540=true := by
  apply strongMaskedBridge_of_rows
  intro c hc
  by_cases hh : c < 510
  · exact h c hh
  · exact strongMaskedRow_high 540 c (by omega)

end Exact

theorem conjecture37_of_strongMasked (hbridge : Exact.strongMaskedBridge 540=true) :
    (∀ a b c : ℕ, ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m) ∧
    (∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1))) :=
  conjecture37_of_masked (Exact.strongMaskedBridge_to_masked hbridge)

end ShortSpider
