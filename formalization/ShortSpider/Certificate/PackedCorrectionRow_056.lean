import ShortSpider.Certificate.PackedCorrection_056_000_061
namespace ShortSpider.Packed
theorem PackedCorrectionRow_056 : (List.range (56+5)).all (fun b=>Exact.linearCorrectionCase b 56)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 61
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_056_000_061 (b-0) (by omega)
  omega
end ShortSpider.Packed
