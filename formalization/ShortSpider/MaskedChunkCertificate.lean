import ShortSpider.MaskedBridge
import ShortSpider.ChunkCertificate

namespace ShortSpider.Exact

/-- Verify only the unmasked initial prefix. A single kernel certificate
at the cutoff and the proved monotonicity cover its entire suffix. -/
theorem maskedRow_of_prefix (bound c cut : ℕ)
    (hcut : cut ≤ bound-c)
    (hmask : cut=bound-c ∨ tightMask cut c=true)
    (hbase : ∀ block < chunkCount cut, baseChunk (c+cut) c block=true)
    (hcorr : (tightMask 0 c=true ∧ tightMask 1 c=true) ∨
      ∀ block < chunkCount (c+5), correctionChunk c block=true) :
    maskedRow bound c=true := by
  have hbaseAll : (List.range cut).all (fun a => linearBaseCase a c)=true := by
    apply (chunkedAll_eq_true _ _).mp
    apply List.all_eq_true.mpr
    intro block hb
    have hh := hbase block (List.mem_range.mp hb)
    unfold baseChunk at hh
    rwa [show c+cut-c=cut by omega] at hh
  unfold maskedRow
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range.mp ha
    by_cases hi : a < cut
    · have hh := List.all_eq_true.mp hbaseAll a (List.mem_range.mpr hi)
      simp [maskedBaseCase,hh]
    · have ht := hmask.resolve_left (by omega)
      have hm := tightMask_mono_a (show cut ≤ a by omega) ht
      simp [maskedBaseCase,hm]
  · apply List.all_eq_true.mpr
    intro b hb
    rcases hcorr with ⟨h0,h1⟩ | hcorr
    · simp [maskedCorrectionCase,h0,h1]
    · have hcorrAll : (List.range (c+5)).all (fun b=>linearCorrectionCase b c)=true := by
        apply (chunkedAll_eq_true _ _).mp
        apply List.all_eq_true.mpr
        intro block hblock
        exact hcorr block (List.mem_range.mp hblock)
      have hh := List.all_eq_true.mp hcorrAll b hb
      simp [maskedCorrectionCase,hh]

theorem maskedBridge_of_rows (bound : ℕ)
    (h : ∀ c < bound, maskedRow bound c=true) : maskedBridge bound=true := by
  unfold maskedBridge
  apply List.all_eq_true.mpr
  intro c hc
  exact h c (List.mem_range.mp hc)

end ShortSpider.Exact
