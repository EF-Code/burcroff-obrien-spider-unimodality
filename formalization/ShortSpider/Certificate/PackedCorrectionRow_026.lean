import ShortSpider.Certificate.PackedCorrection_026_000_031
namespace ShortSpider.Packed
theorem PackedCorrectionRow_026 : (List.range (26+5)).all (fun b=>Exact.linearCorrectionCase b 26)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 31
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_026_000_031 (b-0) (by omega)
  omega
end ShortSpider.Packed
