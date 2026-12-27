import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_131_000
import ShortSpider.Certificate.NativeKernelBase_131_001
import ShortSpider.Certificate.NativeKernelBase_131_002
import ShortSpider.Certificate.NativeKernelBase_131_003
import ShortSpider.Certificate.NativeKernelBase_131_004
import ShortSpider.Certificate.NativeKernelBase_131_005
import ShortSpider.Certificate.NativeKernelBase_131_006
import ShortSpider.Certificate.NativeKernelBase_131_007
import ShortSpider.Certificate.NativeKernelBase_131_008
import ShortSpider.Certificate.NativeKernelBase_131_009
namespace ShortSpider.Packed
theorem PackedBaseRow_131 : (List.range 10).all (fun a=>Exact.linearBaseCase a 131)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 1
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 0 1 NativeCore.NativeKernelBase_131_000 (a-0) (by omega)
  by_cases h1 : a < 2
  · have he : 1+(a-1)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 1 1 NativeCore.NativeKernelBase_131_001 (a-1) (by omega)
  by_cases h2 : a < 3
  · have he : 2+(a-2)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 2 1 NativeCore.NativeKernelBase_131_002 (a-2) (by omega)
  by_cases h3 : a < 4
  · have he : 3+(a-3)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 3 1 NativeCore.NativeKernelBase_131_003 (a-3) (by omega)
  by_cases h4 : a < 5
  · have he : 4+(a-4)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 4 1 NativeCore.NativeKernelBase_131_004 (a-4) (by omega)
  by_cases h5 : a < 6
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 5 1 NativeCore.NativeKernelBase_131_005 (a-5) (by omega)
  by_cases h6 : a < 7
  · have he : 6+(a-6)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 6 1 NativeCore.NativeKernelBase_131_006 (a-6) (by omega)
  by_cases h7 : a < 8
  · have he : 7+(a-7)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 7 1 NativeCore.NativeKernelBase_131_007 (a-7) (by omega)
  by_cases h8 : a < 9
  · have he : 8+(a-8)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 8 1 NativeCore.NativeKernelBase_131_008 (a-8) (by omega)
  by_cases h9 : a < 10
  · have he : 9+(a-9)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 131 9 1 NativeCore.NativeKernelBase_131_009 (a-9) (by omega)
  omega
end ShortSpider.Packed
