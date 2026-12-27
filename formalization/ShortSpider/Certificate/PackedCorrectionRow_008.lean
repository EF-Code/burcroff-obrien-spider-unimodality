import ShortSpider.Certificate.PackedCorrection_008_000_013
namespace ShortSpider.Packed
theorem PackedCorrectionRow_008 : (List.range (8+5)).all (fun b=>Exact.linearCorrectionCase b 8)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 13
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_008_000_013 (b-0) (by omega)
  omega
end ShortSpider.Packed
