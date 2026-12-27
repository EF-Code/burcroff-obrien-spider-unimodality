import ShortSpider.Certificate.PackedCorrection_159_000_100
import ShortSpider.Certificate.PackedCorrection_159_100_164
namespace ShortSpider.Packed
theorem PackedCorrectionRow_159 : (List.range (159+5)).all (fun b=>Exact.linearCorrectionCase b 159)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_159_000_100 (b-0) (by omega)
  by_cases h100 : b < 164
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_159_100_164 (b-100) (by omega)
  omega
end ShortSpider.Packed
