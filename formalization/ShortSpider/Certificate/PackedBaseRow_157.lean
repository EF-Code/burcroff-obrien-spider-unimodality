import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_157_000
namespace ShortSpider.Packed
theorem PackedBaseRow_157 : (List.range 5).all (fun a=>Exact.linearBaseCase a 157)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 157 0 5 NativeCore.NativeKernelBase_157_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
