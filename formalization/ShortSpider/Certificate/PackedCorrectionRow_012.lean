import ShortSpider.Certificate.PackedCorrection_012_000_017
namespace ShortSpider.Packed
theorem PackedCorrectionRow_012 : (List.range (12+5)).all (fun b=>Exact.linearCorrectionCase b 12)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 17
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_012_000_017 (b-0) (by omega)
  omega
end ShortSpider.Packed
