import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_158_000
namespace ShortSpider.Packed
theorem PackedBaseRow_158 : (List.range 5).all (fun a=>Exact.linearBaseCase a 158)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 158 0 5 NativeCore.NativeKernelBase_158_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
