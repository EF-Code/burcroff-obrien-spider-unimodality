import ShortSpider.Certificate.PackedCorrection_070_000_075
namespace ShortSpider.Packed
theorem PackedCorrectionRow_070 : (List.range (70+5)).all (fun b=>Exact.linearCorrectionCase b 70)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 75
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_070_000_075 (b-0) (by omega)
  omega
end ShortSpider.Packed
