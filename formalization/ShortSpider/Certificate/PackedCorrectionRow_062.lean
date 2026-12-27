import ShortSpider.Certificate.PackedCorrection_062_000_067
namespace ShortSpider.Packed
theorem PackedCorrectionRow_062 : (List.range (62+5)).all (fun b=>Exact.linearCorrectionCase b 62)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 67
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_062_000_067 (b-0) (by omega)
  omega
end ShortSpider.Packed
