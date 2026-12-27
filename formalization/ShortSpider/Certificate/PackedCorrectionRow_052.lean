import ShortSpider.Certificate.PackedCorrection_052_000_057
namespace ShortSpider.Packed
theorem PackedCorrectionRow_052 : (List.range (52+5)).all (fun b=>Exact.linearCorrectionCase b 52)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 57
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_052_000_057 (b-0) (by omega)
  omega
end ShortSpider.Packed
