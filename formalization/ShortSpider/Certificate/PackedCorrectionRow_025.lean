import ShortSpider.Certificate.PackedCorrection_025_000_030
namespace ShortSpider.Packed
theorem PackedCorrectionRow_025 : (List.range (25+5)).all (fun b=>Exact.linearCorrectionCase b 25)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 30
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_025_000_030 (b-0) (by omega)
  omega
end ShortSpider.Packed
