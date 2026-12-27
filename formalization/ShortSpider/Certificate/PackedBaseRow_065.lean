import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_065_000
import ShortSpider.Certificate.NativeKernelBase_065_005
import ShortSpider.Certificate.NativeKernelBase_065_010
import ShortSpider.Certificate.NativeKernelBase_065_015
import ShortSpider.Certificate.NativeKernelBase_065_020
import ShortSpider.Certificate.NativeKernelBase_065_025
import ShortSpider.Certificate.NativeKernelBase_065_030
import ShortSpider.Certificate.NativeKernelBase_065_035
namespace ShortSpider.Packed
theorem PackedBaseRow_065 : (List.range 37).all (fun a=>Exact.linearBaseCase a 65)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 0 5 NativeCore.NativeKernelBase_065_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 5 5 NativeCore.NativeKernelBase_065_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 10 5 NativeCore.NativeKernelBase_065_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 15 5 NativeCore.NativeKernelBase_065_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 20 5 NativeCore.NativeKernelBase_065_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 25 5 NativeCore.NativeKernelBase_065_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 30 5 NativeCore.NativeKernelBase_065_030 (a-30) (by omega)
  by_cases h35 : a < 37
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 65 35 2 NativeCore.NativeKernelBase_065_035 (a-35) (by omega)
  omega
end ShortSpider.Packed
