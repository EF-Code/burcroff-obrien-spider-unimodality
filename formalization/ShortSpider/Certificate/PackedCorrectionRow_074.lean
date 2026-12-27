import ShortSpider.Certificate.PackedCorrection_074_000_079
namespace ShortSpider.Packed
theorem PackedCorrectionRow_074 : (List.range (74+5)).all (fun b=>Exact.linearCorrectionCase b 74)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 79
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_074_000_079 (b-0) (by omega)
  omega
end ShortSpider.Packed
