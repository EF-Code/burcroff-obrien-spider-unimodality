import ShortSpider.Certificate.PackedCorrection_045_000_050
namespace ShortSpider.Packed
theorem PackedCorrectionRow_045 : (List.range (45+5)).all (fun b=>Exact.linearCorrectionCase b 45)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 50
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_045_000_050 (b-0) (by omega)
  omega
end ShortSpider.Packed
