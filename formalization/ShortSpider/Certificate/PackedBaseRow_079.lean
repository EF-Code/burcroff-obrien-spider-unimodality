import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_079_000
import ShortSpider.Certificate.NativeKernelBase_079_005
import ShortSpider.Certificate.NativeKernelBase_079_010
import ShortSpider.Certificate.NativeKernelBase_079_015
import ShortSpider.Certificate.NativeKernelBase_079_020
namespace ShortSpider.Packed
theorem PackedBaseRow_079 : (List.range 23).all (fun a=>Exact.linearBaseCase a 79)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 79 0 5 NativeCore.NativeKernelBase_079_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 79 5 5 NativeCore.NativeKernelBase_079_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 79 10 5 NativeCore.NativeKernelBase_079_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 79 15 5 NativeCore.NativeKernelBase_079_015 (a-15) (by omega)
  by_cases h20 : a < 23
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 79 20 3 NativeCore.NativeKernelBase_079_020 (a-20) (by omega)
  omega
end ShortSpider.Packed
