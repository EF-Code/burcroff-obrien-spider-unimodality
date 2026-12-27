import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_171_000
namespace ShortSpider.Packed
theorem PackedBaseRow_171 : (List.range 3).all (fun a=>Exact.linearBaseCase a 171)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 3
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 171 0 3 NativeCore.NativeKernelBase_171_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
