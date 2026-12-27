import ShortSpider.Certificate.PackedCorrection_017_000_022
namespace ShortSpider.Packed
theorem PackedCorrectionRow_017 : (List.range (17+5)).all (fun b=>Exact.linearCorrectionCase b 17)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 22
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_017_000_022 (b-0) (by omega)
  omega
end ShortSpider.Packed
