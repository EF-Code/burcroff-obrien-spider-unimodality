import ShortSpider.Certificate.PackedCorrection_112_000_100
import ShortSpider.Certificate.PackedCorrection_112_100_117
namespace ShortSpider.Packed
theorem PackedCorrectionRow_112 : (List.range (112+5)).all (fun b=>Exact.linearCorrectionCase b 112)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_112_000_100 (b-0) (by omega)
  by_cases h100 : b < 117
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_112_100_117 (b-100) (by omega)
  omega
end ShortSpider.Packed
