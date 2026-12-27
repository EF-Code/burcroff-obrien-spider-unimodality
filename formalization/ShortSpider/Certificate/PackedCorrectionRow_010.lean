import ShortSpider.Certificate.PackedCorrection_010_000_015
namespace ShortSpider.Packed
theorem PackedCorrectionRow_010 : (List.range (10+5)).all (fun b=>Exact.linearCorrectionCase b 10)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 15
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_010_000_015 (b-0) (by omega)
  omega
end ShortSpider.Packed
