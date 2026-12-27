import ShortSpider.Certificate.PackedCorrection_037_000_042
namespace ShortSpider.Packed
theorem PackedCorrectionRow_037 : (List.range (37+5)).all (fun b=>Exact.linearCorrectionCase b 37)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 42
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_037_000_042 (b-0) (by omega)
  omega
end ShortSpider.Packed
