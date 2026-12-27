import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_160_000
import ShortSpider.Certificate.NativeKernelBase_160_001
import ShortSpider.Certificate.NativeKernelBase_160_002
import ShortSpider.Certificate.NativeKernelBase_160_003
import ShortSpider.Certificate.NativeKernelBase_160_004
namespace ShortSpider.Packed
theorem PackedBaseRow_160 : (List.range 5).all (fun a=>Exact.linearBaseCase a 160)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 1
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 160 0 1 NativeCore.NativeKernelBase_160_000 (a-0) (by omega)
  by_cases h1 : a < 2
  · have he : 1+(a-1)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 160 1 1 NativeCore.NativeKernelBase_160_001 (a-1) (by omega)
  by_cases h2 : a < 3
  · have he : 2+(a-2)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 160 2 1 NativeCore.NativeKernelBase_160_002 (a-2) (by omega)
  by_cases h3 : a < 4
  · have he : 3+(a-3)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 160 3 1 NativeCore.NativeKernelBase_160_003 (a-3) (by omega)
  by_cases h4 : a < 5
  · have he : 4+(a-4)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 160 4 1 NativeCore.NativeKernelBase_160_004 (a-4) (by omega)
  omega
end ShortSpider.Packed
