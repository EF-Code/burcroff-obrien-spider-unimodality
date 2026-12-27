import ShortSpider.Certificate.PackedCorrection_164_000_100
import ShortSpider.Certificate.PackedCorrection_164_100_169
namespace ShortSpider.Packed
theorem PackedCorrectionRow_164 : (List.range (164+5)).all (fun b=>Exact.linearCorrectionCase b 164)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_164_000_100 (b-0) (by omega)
  by_cases h100 : b < 169
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_164_100_169 (b-100) (by omega)
  omega
end ShortSpider.Packed
