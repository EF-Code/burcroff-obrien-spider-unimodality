import ShortSpider.Certificate.PackedCorrection_065_000_070
namespace ShortSpider.Packed
theorem PackedCorrectionRow_065 : (List.range (65+5)).all (fun b=>Exact.linearCorrectionCase b 65)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 70
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_065_000_070 (b-0) (by omega)
  omega
end ShortSpider.Packed
