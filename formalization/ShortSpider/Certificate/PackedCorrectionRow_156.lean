import ShortSpider.Certificate.PackedCorrection_156_000_100
import ShortSpider.Certificate.PackedCorrection_156_100_161
namespace ShortSpider.Packed
theorem PackedCorrectionRow_156 : (List.range (156+5)).all (fun b=>Exact.linearCorrectionCase b 156)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_156_000_100 (b-0) (by omega)
  by_cases h100 : b < 161
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_156_100_161 (b-100) (by omega)
  omega
end ShortSpider.Packed
