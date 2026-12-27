import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_134_000
import ShortSpider.Certificate.NativeKernelBase_134_005
namespace ShortSpider.Packed
theorem PackedBaseRow_134 : (List.range 10).all (fun a=>Exact.linearBaseCase a 134)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 134 0 5 NativeCore.NativeKernelBase_134_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 134 5 5 NativeCore.NativeKernelBase_134_005 (a-5) (by omega)
  omega
end ShortSpider.Packed
