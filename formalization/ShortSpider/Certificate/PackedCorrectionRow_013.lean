import ShortSpider.Certificate.PackedCorrection_013_000_018
namespace ShortSpider.Packed
theorem PackedCorrectionRow_013 : (List.range (13+5)).all (fun b=>Exact.linearCorrectionCase b 13)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 18
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_013_000_018 (b-0) (by omega)
  omega
end ShortSpider.Packed
