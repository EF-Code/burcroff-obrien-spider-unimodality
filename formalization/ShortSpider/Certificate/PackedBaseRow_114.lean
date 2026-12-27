import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_114_000
import ShortSpider.Certificate.NativeKernelBase_114_005
import ShortSpider.Certificate.NativeKernelBase_114_010
namespace ShortSpider.Packed
theorem PackedBaseRow_114 : (List.range 14).all (fun a=>Exact.linearBaseCase a 114)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 114 0 5 NativeCore.NativeKernelBase_114_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 114 5 5 NativeCore.NativeKernelBase_114_005 (a-5) (by omega)
  by_cases h10 : a < 14
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 114 10 4 NativeCore.NativeKernelBase_114_010 (a-10) (by omega)
  omega
end ShortSpider.Packed
