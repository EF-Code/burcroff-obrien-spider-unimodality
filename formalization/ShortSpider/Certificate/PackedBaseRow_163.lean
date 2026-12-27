import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_163_000
namespace ShortSpider.Packed
theorem PackedBaseRow_163 : (List.range 4).all (fun a=>Exact.linearBaseCase a 163)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 4
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 163 0 4 NativeCore.NativeKernelBase_163_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
