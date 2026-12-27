import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_179_000
namespace ShortSpider.Packed
theorem PackedBaseRow_179 : (List.range 1).all (fun a=>Exact.linearBaseCase a 179)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 1
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 179 0 1 NativeCore.NativeKernelBase_179_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
