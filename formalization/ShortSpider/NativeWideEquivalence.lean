import ShortSpider.NativeWide
import ShortSpider.NativeMaskedEquivalence
import ShortSpider.WideMaskedBridge
namespace ShortSpider.NativeCore
theorem halfMask_wide_eq (a c : Nat) : halfMask_wide a c=ShortSpider.halfMask_wide a c := rfl
theorem maskedBaseCase_wide_eq (a c : Nat) : maskedBaseCase_wide a c=Exact.maskedBaseCase_wide a c := by
  unfold maskedBaseCase_wide Exact.maskedBaseCase_wide
  simp only [halfMask_wide_eq,linearBaseCase_eq]
theorem maskedCorrectionCase_wide_eq (b c : Nat) : maskedCorrectionCase_wide b c=Exact.maskedCorrectionCase_wide b c := by
  unfold maskedCorrectionCase_wide Exact.maskedCorrectionCase_wide
  simp only [linearCorrectionCase_eq]
theorem maskedRow_wide_eq (bound c : Nat) : maskedRow_wide bound c=Exact.maskedRow_wide bound c := by
  unfold maskedRow_wide Exact.maskedRow_wide
  simp only [maskedBaseCase_wide_eq,maskedCorrectionCase_wide_eq]
theorem maskedBridge_wide_eq (bound : Nat) : maskedBridge_wide bound=Exact.maskedBridge_wide bound := by
  unfold maskedBridge_wide Exact.maskedBridge_wide
  rw [show maskedRow_wide bound=Exact.maskedRow_wide bound from funext (maskedRow_wide_eq bound)]
end ShortSpider.NativeCore
