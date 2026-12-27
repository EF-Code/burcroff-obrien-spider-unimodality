import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_015_000
import ShortSpider.Certificate.NativeKernelBase_015_005
import ShortSpider.Certificate.NativeKernelBase_015_010
import ShortSpider.Certificate.NativeKernelBase_015_015
import ShortSpider.Certificate.NativeKernelBase_015_020
import ShortSpider.Certificate.NativeKernelBase_015_025
import ShortSpider.Certificate.NativeKernelBase_015_030
import ShortSpider.Certificate.NativeKernelBase_015_035
import ShortSpider.Certificate.NativeKernelBase_015_040
namespace ShortSpider.Packed
theorem PackedBaseRow_015 : (List.range 44).all (fun a=>Exact.linearBaseCase a 15)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 0 5 NativeCore.NativeKernelBase_015_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 5 5 NativeCore.NativeKernelBase_015_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 10 5 NativeCore.NativeKernelBase_015_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 15 5 NativeCore.NativeKernelBase_015_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 20 5 NativeCore.NativeKernelBase_015_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 25 5 NativeCore.NativeKernelBase_015_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 30 5 NativeCore.NativeKernelBase_015_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 35 5 NativeCore.NativeKernelBase_015_035 (a-35) (by omega)
  by_cases h40 : a < 44
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 15 40 4 NativeCore.NativeKernelBase_015_040 (a-40) (by omega)
  omega
end ShortSpider.Packed
