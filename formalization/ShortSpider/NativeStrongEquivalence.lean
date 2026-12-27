import ShortSpider.NativeStrong
import ShortSpider.NativeMaskedEquivalence
import ShortSpider.StrongMask
namespace ShortSpider.NativeCore

theorem halfMask_eq (a c : Nat) : halfMask a c=ShortSpider.halfMask a c := rfl

theorem strongCorrectionMask_eq (c : Nat) : strongCorrectionMask c=Exact.strongCorrectionMask c := by
  unfold strongCorrectionMask Exact.strongCorrectionMask
  simp only [tightMask_eq,halfMask_eq]

theorem strongCorrectionCase_eq (b c : Nat) : strongCorrectionCase b c=Exact.strongCorrectionCase b c := by
  unfold strongCorrectionCase Exact.strongCorrectionCase
  simp only [strongCorrectionMask_eq,linearCorrectionCase_eq]

theorem strongMaskedRow_eq (bound c : Nat) : strongMaskedRow bound c=Exact.strongMaskedRow bound c := by
  unfold strongMaskedRow Exact.strongMaskedRow
  simp only [maskedBaseCase_eq,strongCorrectionCase_eq]

theorem strongMaskedBridge_eq (bound : Nat) : strongMaskedBridge bound=Exact.strongMaskedBridge bound := by
  unfold strongMaskedBridge Exact.strongMaskedBridge
  rw [show strongMaskedRow bound=Exact.strongMaskedRow bound from funext (strongMaskedRow_eq bound)]
end ShortSpider.NativeCore
