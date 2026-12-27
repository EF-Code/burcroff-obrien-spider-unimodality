import ShortSpider.Certificate.PackedCorrection_079_000_084
namespace ShortSpider.Packed
theorem PackedCorrectionRow_079 : (List.range (79+5)).all (fun b=>Exact.linearCorrectionCase b 79)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 84
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_079_000_084 (b-0) (by omega)
  omega
end ShortSpider.Packed
