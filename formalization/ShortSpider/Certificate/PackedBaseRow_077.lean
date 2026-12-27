import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_077_000
import ShortSpider.Certificate.NativeKernelBase_077_005
import ShortSpider.Certificate.NativeKernelBase_077_010
import ShortSpider.Certificate.NativeKernelBase_077_015
import ShortSpider.Certificate.NativeKernelBase_077_020
import ShortSpider.Certificate.NativeKernelBase_077_025
namespace ShortSpider.Packed
theorem PackedBaseRow_077 : (List.range 27).all (fun a=>Exact.linearBaseCase a 77)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 0 5 NativeCore.NativeKernelBase_077_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 5 5 NativeCore.NativeKernelBase_077_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 10 5 NativeCore.NativeKernelBase_077_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 15 5 NativeCore.NativeKernelBase_077_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 20 5 NativeCore.NativeKernelBase_077_020 (a-20) (by omega)
  by_cases h25 : a < 27
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 77 25 2 NativeCore.NativeKernelBase_077_025 (a-25) (by omega)
  omega
end ShortSpider.Packed
