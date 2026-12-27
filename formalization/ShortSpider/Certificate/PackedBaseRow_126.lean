import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_126_000
import ShortSpider.Certificate.NativeKernelBase_126_005
import ShortSpider.Certificate.NativeKernelBase_126_010
namespace ShortSpider.Packed
theorem PackedBaseRow_126 : (List.range 11).all (fun a=>Exact.linearBaseCase a 126)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 126 0 5 NativeCore.NativeKernelBase_126_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 126 5 5 NativeCore.NativeKernelBase_126_005 (a-5) (by omega)
  by_cases h10 : a < 11
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 126 10 1 NativeCore.NativeKernelBase_126_010 (a-10) (by omega)
  omega
end ShortSpider.Packed
