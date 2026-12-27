import ShortSpider.Certificate.PackedCorrection_028_000_033
namespace ShortSpider.Packed
theorem PackedCorrectionRow_028 : (List.range (28+5)).all (fun b=>Exact.linearCorrectionCase b 28)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 33
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_028_000_033 (b-0) (by omega)
  omega
end ShortSpider.Packed
