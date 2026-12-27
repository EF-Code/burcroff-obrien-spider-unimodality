import ShortSpider.Certificate.PackedCorrection_033_000_038
namespace ShortSpider.Packed
theorem PackedCorrectionRow_033 : (List.range (33+5)).all (fun b=>Exact.linearCorrectionCase b 33)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 38
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_033_000_038 (b-0) (by omega)
  omega
end ShortSpider.Packed
