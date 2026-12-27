import ShortSpider.Certificate.PackedCorrection_139_000_100
import ShortSpider.Certificate.PackedCorrection_139_100_144
namespace ShortSpider.Packed
theorem PackedCorrectionRow_139 : (List.range (139+5)).all (fun b=>Exact.linearCorrectionCase b 139)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_139_000_100 (b-0) (by omega)
  by_cases h100 : b < 144
  · have he : 100+(b-100)=b := by omega
    rw [← he]
    exact PackedCorrection_139_100_144 (b-100) (by omega)
  omega
end ShortSpider.Packed
