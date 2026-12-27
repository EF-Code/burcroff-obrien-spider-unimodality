import ShortSpider.Certificate.PackedCorrection_060_000_065
namespace ShortSpider.Packed
theorem PackedCorrectionRow_060 : (List.range (60+5)).all (fun b=>Exact.linearCorrectionCase b 60)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 65
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_060_000_065 (b-0) (by omega)
  omega
end ShortSpider.Packed
