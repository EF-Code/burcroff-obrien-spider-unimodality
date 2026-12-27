import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_116_000
import ShortSpider.Certificate.NativeKernelBase_116_005
import ShortSpider.Certificate.NativeKernelBase_116_010
namespace ShortSpider.Packed
theorem PackedBaseRow_116 : (List.range 13).all (fun a=>Exact.linearBaseCase a 116)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 116 0 5 NativeCore.NativeKernelBase_116_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 116 5 5 NativeCore.NativeKernelBase_116_005 (a-5) (by omega)
  by_cases h10 : a < 13
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 116 10 3 NativeCore.NativeKernelBase_116_010 (a-10) (by omega)
  omega
end ShortSpider.Packed
