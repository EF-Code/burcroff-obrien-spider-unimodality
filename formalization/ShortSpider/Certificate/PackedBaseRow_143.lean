import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_143_000
import ShortSpider.Certificate.NativeKernelBase_143_001
import ShortSpider.Certificate.NativeKernelBase_143_002
import ShortSpider.Certificate.NativeKernelBase_143_003
import ShortSpider.Certificate.NativeKernelBase_143_004
import ShortSpider.Certificate.NativeKernelBase_143_005
import ShortSpider.Certificate.NativeKernelBase_143_006
import ShortSpider.Certificate.NativeKernelBase_143_007
namespace ShortSpider.Packed
theorem PackedBaseRow_143 : (List.range 8).all (fun a=>Exact.linearBaseCase a 143)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 1
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 0 1 NativeCore.NativeKernelBase_143_000 (a-0) (by omega)
  by_cases h1 : a < 2
  · have he : 1+(a-1)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 1 1 NativeCore.NativeKernelBase_143_001 (a-1) (by omega)
  by_cases h2 : a < 3
  · have he : 2+(a-2)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 2 1 NativeCore.NativeKernelBase_143_002 (a-2) (by omega)
  by_cases h3 : a < 4
  · have he : 3+(a-3)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 3 1 NativeCore.NativeKernelBase_143_003 (a-3) (by omega)
  by_cases h4 : a < 5
  · have he : 4+(a-4)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 4 1 NativeCore.NativeKernelBase_143_004 (a-4) (by omega)
  by_cases h5 : a < 6
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 5 1 NativeCore.NativeKernelBase_143_005 (a-5) (by omega)
  by_cases h6 : a < 7
  · have he : 6+(a-6)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 6 1 NativeCore.NativeKernelBase_143_006 (a-6) (by omega)
  by_cases h7 : a < 8
  · have he : 7+(a-7)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 143 7 1 NativeCore.NativeKernelBase_143_007 (a-7) (by omega)
  omega
end ShortSpider.Packed
