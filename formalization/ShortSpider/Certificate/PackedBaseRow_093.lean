import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_093_000
import ShortSpider.Certificate.NativeKernelBase_093_005
import ShortSpider.Certificate.NativeKernelBase_093_010
import ShortSpider.Certificate.NativeKernelBase_093_015
namespace ShortSpider.Packed
theorem PackedBaseRow_093 : (List.range 18).all (fun a=>Exact.linearBaseCase a 93)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 93 0 5 NativeCore.NativeKernelBase_093_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 93 5 5 NativeCore.NativeKernelBase_093_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 93 10 5 NativeCore.NativeKernelBase_093_010 (a-10) (by omega)
  by_cases h15 : a < 18
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 93 15 3 NativeCore.NativeKernelBase_093_015 (a-15) (by omega)
  omega
end ShortSpider.Packed
