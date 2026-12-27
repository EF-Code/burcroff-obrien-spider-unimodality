import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_075_000
import ShortSpider.Certificate.NativeKernelBase_075_005
import ShortSpider.Certificate.NativeKernelBase_075_010
import ShortSpider.Certificate.NativeKernelBase_075_015
import ShortSpider.Certificate.NativeKernelBase_075_020
import ShortSpider.Certificate.NativeKernelBase_075_025
import ShortSpider.Certificate.NativeKernelBase_075_030
namespace ShortSpider.Packed
theorem PackedBaseRow_075 : (List.range 31).all (fun a=>Exact.linearBaseCase a 75)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 0 5 NativeCore.NativeKernelBase_075_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 5 5 NativeCore.NativeKernelBase_075_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 10 5 NativeCore.NativeKernelBase_075_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 15 5 NativeCore.NativeKernelBase_075_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 20 5 NativeCore.NativeKernelBase_075_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 25 5 NativeCore.NativeKernelBase_075_025 (a-25) (by omega)
  by_cases h30 : a < 31
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 75 30 1 NativeCore.NativeKernelBase_075_030 (a-30) (by omega)
  omega
end ShortSpider.Packed
