import ShortSpider.NativePackedBaseEquivalence
import ShortSpider.Certificate.NativeKernelBase_174_000
namespace ShortSpider.Packed
theorem PackedBaseRow_174 : (List.range 2).all (fun a=>Exact.linearBaseCase a 174)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 2
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact NativeCore.kernelBaseChunk_sound 174 0 2 NativeCore.NativeKernelBase_174_000 (a-0) (by omega)
  omega
end ShortSpider.Packed
