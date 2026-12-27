import ShortSpider.CombinedMaskedBridge
import ShortSpider.WideChunkCertificate

namespace ShortSpider.Exact

theorem combinedRow_of_prefix (bound c cut : ℕ)
    (hmask : cut=bound-c ∨ baseMask cut c=true)
    (hbase : (List.range cut).all (fun a=>linearBaseCase a c)=true)
    (hcorr : 181≤c ∨ (List.range (c+5)).all (fun b=>linearCorrectionCase b c)=true) :
    maskedRow_combined bound c=true := by
  unfold maskedRow_combined
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range.mp ha
    by_cases hi : a<cut
    · have hh := List.all_eq_true.mp hbase a (List.mem_range.mpr hi)
      simp [maskedBaseCase_combined,hh]
    · have ht := hmask.resolve_left (by omega)
      have hm := baseMask_mono_a (show cut≤a by omega) ht
      simp [maskedBaseCase_combined,hm]
  · apply List.all_eq_true.mpr
    intro b hb
    rcases hcorr with hm|hcorr
    · simp [maskedCorrectionCase_combined,hm]
    · have hh := List.all_eq_true.mp hcorr b hb
      simp [maskedCorrectionCase_combined,hh]

theorem combinedRow_high (bound c : ℕ) (hc : 183≤c) :
    maskedRow_combined bound c=true := by
  apply combinedRow_of_prefix bound c 0
  · right
    unfold baseMask
    exact Bool.or_eq_true_iff.mpr (Or.inl (halfMask_mono_c_wide hc wideMask0_183))
  · rfl
  · exact Or.inl (by omega)

theorem combinedBridge_of_low_rows
    (h : ∀ c < 183, maskedRow_combined 540 c=true) : maskedBridge_combined 540=true := by
  unfold maskedBridge_combined
  apply List.all_eq_true.mpr
  intro c hc
  by_cases hh : c < 183
  · exact h c hh
  · exact combinedRow_high 540 c (by omega)

end ShortSpider.Exact
