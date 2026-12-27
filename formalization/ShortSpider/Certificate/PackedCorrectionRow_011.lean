import ShortSpider.Certificate.PackedCorrection_011_000_016
namespace ShortSpider.Packed
theorem PackedCorrectionRow_011 : (List.range (11+5)).all (fun b=>Exact.linearCorrectionCase b 11)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 16
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_011_000_016 (b-0) (by omega)
  omega
end ShortSpider.Packed
