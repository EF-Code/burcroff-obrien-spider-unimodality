import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_145_000
import ShortSpider.Certificate.NativeKernelBase_145_005
namespace ShortSpider.Packed
theorem PackedBaseRow_145 : (List.range 8).all (fun a=>Exact.linearBaseCase a 145)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 145 0 5 NativeCore.NativeKernelBase_145_000 (a-0) (by omega)
  by_cases h5 : a < 8
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 145 5 3 NativeCore.NativeKernelBase_145_005 (a-5) (by omega)
  omega
end ShortSpider.Packed
