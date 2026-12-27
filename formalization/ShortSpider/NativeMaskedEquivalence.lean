import ShortSpider.NativeMasked
import ShortSpider.NativeEquivalence
import ShortSpider.MaskedBridge

namespace ShortSpider.NativeCore

theorem tightMask_eq (a c : Nat) : tightMask a c=ShortSpider.tightMask a c := rfl

theorem maskedBaseCase_eq (a c : Nat) : maskedBaseCase a c=Exact.maskedBaseCase a c := by
  unfold maskedBaseCase Exact.maskedBaseCase
  simp only [tightMask_eq,linearBaseCase_eq]

theorem maskedCorrectionCase_eq (b c : Nat) : maskedCorrectionCase b c=Exact.maskedCorrectionCase b c := by
  unfold maskedCorrectionCase Exact.maskedCorrectionCase
  simp only [tightMask_eq,linearCorrectionCase_eq]

theorem maskedRow_eq (bound c : Nat) : maskedRow bound c=Exact.maskedRow bound c := by
  unfold maskedRow Exact.maskedRow
  simp only [maskedBaseCase_eq,maskedCorrectionCase_eq]

theorem maskedBridge_eq (bound : Nat) : maskedBridge bound=Exact.maskedBridge bound := by
  unfold maskedBridge Exact.maskedBridge
  rw [show maskedRow bound=Exact.maskedRow bound from funext (maskedRow_eq bound)]

end ShortSpider.NativeCore
