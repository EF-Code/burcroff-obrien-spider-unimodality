import ShortSpider.Certificate.PackedCorrection_103_000_100
import ShortSpider.Certificate.PackedCorrection_103_100_108
namespace ShortSpider.Packed
theorem PackedCorrectionRow_103 : (List.range (103+5)).all (fun b=>Exact.linearCorrectionCase b 103)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_103_000_100 (b-0) (by omega)
  by_cases h100 : b < 108
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_103_100_108 (b-100) (by omega)
  omega
end ShortSpider.Packed
