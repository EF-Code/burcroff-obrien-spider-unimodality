import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_074_000
import ShortSpider.Certificate.NativeKernelBase_074_005
import ShortSpider.Certificate.NativeKernelBase_074_010
import ShortSpider.Certificate.NativeKernelBase_074_015
import ShortSpider.Certificate.NativeKernelBase_074_020
import ShortSpider.Certificate.NativeKernelBase_074_025
import ShortSpider.Certificate.NativeKernelBase_074_030
namespace ShortSpider.Packed
theorem PackedBaseRow_074 : (List.range 33).all (fun a=>Exact.linearBaseCase a 74)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 0 5 NativeCore.NativeKernelBase_074_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 5 5 NativeCore.NativeKernelBase_074_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 10 5 NativeCore.NativeKernelBase_074_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 15 5 NativeCore.NativeKernelBase_074_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 20 5 NativeCore.NativeKernelBase_074_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 25 5 NativeCore.NativeKernelBase_074_025 (a-25) (by omega)
  by_cases h30 : a < 33
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 74 30 3 NativeCore.NativeKernelBase_074_030 (a-30) (by omega)
  omega
end ShortSpider.Packed
