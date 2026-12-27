import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_066_000
import ShortSpider.Certificate.NativeKernelBase_066_005
import ShortSpider.Certificate.NativeKernelBase_066_010
import ShortSpider.Certificate.NativeKernelBase_066_015
import ShortSpider.Certificate.NativeKernelBase_066_020
import ShortSpider.Certificate.NativeKernelBase_066_025
import ShortSpider.Certificate.NativeKernelBase_066_030
import ShortSpider.Certificate.NativeKernelBase_066_035
namespace ShortSpider.Packed
theorem PackedBaseRow_066 : (List.range 36).all (fun a=>Exact.linearBaseCase a 66)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 0 5 NativeCore.NativeKernelBase_066_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 5 5 NativeCore.NativeKernelBase_066_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 10 5 NativeCore.NativeKernelBase_066_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 15 5 NativeCore.NativeKernelBase_066_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 20 5 NativeCore.NativeKernelBase_066_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 25 5 NativeCore.NativeKernelBase_066_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 30 5 NativeCore.NativeKernelBase_066_030 (a-30) (by omega)
  by_cases h35 : a < 36
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 66 35 1 NativeCore.NativeKernelBase_066_035 (a-35) (by omega)
  omega
end ShortSpider.Packed
