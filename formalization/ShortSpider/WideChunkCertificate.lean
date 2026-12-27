import ShortSpider.WideMaskedBridge
namespace ShortSpider.Exact
theorem wideMaskedRow_of_prefix (bound c cut : ℕ)
    (hmask : cut=bound-c ∨ halfMask_wide cut c=true)
    (hbase : ∀ block  <  chunkCount cut, baseChunk (c+cut) c block=true)
    (hcorr : 181 ≤ c ∨
      ∀ block  <  chunkCount (c+5), correctionChunk c block=true) :
    maskedRow_wide bound c=true := by
  have hbaseAll : (List.range cut).all (fun a => linearBaseCase a c)=true := by
    apply (chunkedAll_eq_true _ _).mp
    apply List.all_eq_true.mpr
    intro block hb
    have hh := hbase block (List.mem_range.mp hb)
    unfold baseChunk at hh
    rwa [show c+cut-c=cut by omega] at hh
  unfold maskedRow_wide
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range.mp ha
    by_cases hi : a  <  cut
    · have hh := List.all_eq_true.mp hbaseAll a (List.mem_range.mpr hi)
      simp [maskedBaseCase_wide,hh]
    · have ht := hmask.resolve_left (by omega)
      have hm := halfMask_mono_a_wide (show cut  ≤  a by omega) ht
      simp [maskedBaseCase_wide,hm]
  · apply List.all_eq_true.mpr
    intro b hb
    rcases hcorr with hm | hcorr
    · simp [maskedCorrectionCase_wide,hm]
    · have hcorrAll : (List.range (c+5)).all (fun b=>linearCorrectionCase b c)=true := by
        apply (chunkedAll_eq_true _ _).mp
        apply List.all_eq_true.mpr
        intro block hblock
        exact hcorr block (List.mem_range.mp hblock)
      have hh := List.all_eq_true.mp hcorrAll b hb
      simp [maskedCorrectionCase_wide,hh]

theorem wideMaskedBridge_of_rows (bound : ℕ)
    (h : ∀ c  <  bound, maskedRow_wide bound c=true) : maskedBridge_wide bound=true := by
  unfold maskedBridge_wide
  apply List.all_eq_true.mpr
  intro c hc
  exact h c (List.mem_range.mp hc)

set_option maxHeartbeats 0 in
theorem wideMask0_183 : halfMask_wide 0 183=true := by decide +kernel

theorem wideMaskedRow_high (bound c : ℕ) (hc : 183 ≤ c) :
    maskedRow_wide bound c=true := by
  apply wideMaskedRow_of_prefix bound c 0
  · exact Or.inr (halfMask_mono_c_wide hc wideMask0_183)
  · intro block hb
    unfold chunkCount at hb
    omega
  · exact Or.inl (by omega)

theorem wideMaskedBridge_of_low_rows
    (h : ∀ c < 183, maskedRow_wide 540 c=true) : maskedBridge_wide 540=true := by
  apply wideMaskedBridge_of_rows
  intro c hc
  by_cases hh : c < 183
  · exact h c hh
  · exact wideMaskedRow_high 540 c (by omega)

end ShortSpider.Exact
