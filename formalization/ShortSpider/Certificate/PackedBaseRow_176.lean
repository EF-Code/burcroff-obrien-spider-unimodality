import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_176_000
namespace ShortSpider.Packed
theorem PackedBaseRow_176 : (List.range 2).all (fun a=>Exact.linearBaseCase a 176)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 2
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 176 0 2 NativeCore.NativeKernelBase_176_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
