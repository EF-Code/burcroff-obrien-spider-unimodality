import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_080_000
import ShortSpider.Certificate.NativeKernelBase_080_005
import ShortSpider.Certificate.NativeKernelBase_080_010
import ShortSpider.Certificate.NativeKernelBase_080_015
import ShortSpider.Certificate.NativeKernelBase_080_020
namespace ShortSpider.Packed
theorem PackedBaseRow_080 : (List.range 21).all (fun a=>Exact.linearBaseCase a 80)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 80 0 5 NativeCore.NativeKernelBase_080_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 80 5 5 NativeCore.NativeKernelBase_080_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 80 10 5 NativeCore.NativeKernelBase_080_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 80 15 5 NativeCore.NativeKernelBase_080_015 (a-15) (by omega)
  by_cases h20 : a < 21
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 80 20 1 NativeCore.NativeKernelBase_080_020 (a-20) (by omega)
  omega
end ShortSpider.Packed
