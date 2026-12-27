import ShortSpider.Certificate.PackedCorrection_153_000_100
import ShortSpider.Certificate.PackedCorrection_153_100_158
namespace ShortSpider.Packed
theorem PackedCorrectionRow_153 : (List.range (153+5)).all (fun b=>Exact.linearCorrectionCase b 153)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_153_000_100 (b-0) (by omega)
  by_cases h100 : b < 158
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_153_100_158 (b-100) (by omega)
  omega
end ShortSpider.Packed
