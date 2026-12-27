import ShortSpider.Certificate.PackedCorrection_141_000_100
import ShortSpider.Certificate.PackedCorrection_141_100_146
namespace ShortSpider.Packed
theorem PackedCorrectionRow_141 : (List.range (141+5)).all (fun b=>Exact.linearCorrectionCase b 141)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_141_000_100 (b-0) (by omega)
  by_cases h100 : b < 146
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_141_100_146 (b-100) (by omega)
  omega
end ShortSpider.Packed
