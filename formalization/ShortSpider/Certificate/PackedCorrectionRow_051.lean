import ShortSpider.Certificate.PackedCorrection_051_000_056
namespace ShortSpider.Packed
theorem PackedCorrectionRow_051 : (List.range (51+5)).all (fun b=>Exact.linearCorrectionCase b 51)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 56
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_051_000_056 (b-0) (by omega)
  omega
end ShortSpider.Packed
