import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_076_000
import ShortSpider.Certificate.NativeKernelBase_076_005
import ShortSpider.Certificate.NativeKernelBase_076_010
import ShortSpider.Certificate.NativeKernelBase_076_015
import ShortSpider.Certificate.NativeKernelBase_076_020
import ShortSpider.Certificate.NativeKernelBase_076_025
namespace ShortSpider.Packed
theorem PackedBaseRow_076 : (List.range 29).all (fun a=>Exact.linearBaseCase a 76)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 0 5 NativeCore.NativeKernelBase_076_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 5 5 NativeCore.NativeKernelBase_076_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 10 5 NativeCore.NativeKernelBase_076_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 15 5 NativeCore.NativeKernelBase_076_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 20 5 NativeCore.NativeKernelBase_076_020 (a-20) (by omega)
  by_cases h25 : a < 29
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 76 25 4 NativeCore.NativeKernelBase_076_025 (a-25) (by omega)
  omega
end ShortSpider.Packed
