import ShortSpider.Certificate.PackedAllCorrections
import ShortSpider.CombinedChunkCertificate

namespace ShortSpider.Exact

def baseOnlyBridge (bound : ℕ) : Bool :=
  (List.range bound).all (fun c=>(List.range (bound-c)).all (fun a=>maskedBaseCase_combined a c))

theorem combinedBridge_from_baseOnly (bound : ℕ) (h : baseOnlyBridge bound=true) :
    maskedBridge_combined bound=true := by
  unfold baseOnlyBridge at h
  unfold maskedBridge_combined
  apply List.all_eq_true.mpr
  intro c hc
  unfold maskedRow_combined
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp h c hc,?_⟩
  apply List.all_eq_true.mpr
  intro b hb
  have hh := Packed.allCorrectionCases b c (List.mem_range.mp hb)
  simp [maskedCorrectionCase_combined,linearCorrectionCase_eq,hh]

end ShortSpider.Exact

namespace ShortSpider

theorem conjecture37_of_baseOnly (h : Exact.baseOnlyBridge 540=true) :
    (∀ a b c : ℕ, ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m) ∧
    (∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1))) :=
  conjecture37_of_masked_combined (Exact.combinedBridge_from_baseOnly 540 h)

#print axioms conjecture37_of_baseOnly

end ShortSpider
