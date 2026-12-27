import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_124_000
import ShortSpider.Certificate.NativeKernelBase_124_005
import ShortSpider.Certificate.NativeKernelBase_124_010
namespace ShortSpider.Packed
theorem PackedBaseRow_124 : (List.range 12).all (fun a=>Exact.linearBaseCase a 124)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 124 0 5 NativeCore.NativeKernelBase_124_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 124 5 5 NativeCore.NativeKernelBase_124_005 (a-5) (by omega)
  by_cases h10 : a < 12
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 124 10 2 NativeCore.NativeKernelBase_124_010 (a-10) (by omega)
  omega
end ShortSpider.Packed
