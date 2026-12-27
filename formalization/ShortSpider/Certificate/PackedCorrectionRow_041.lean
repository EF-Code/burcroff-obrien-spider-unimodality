import ShortSpider.Certificate.PackedCorrection_041_000_046
namespace ShortSpider.Packed
theorem PackedCorrectionRow_041 : (List.range (41+5)).all (fun b=>Exact.linearCorrectionCase b 41)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 46
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_041_000_046 (b-0) (by omega)
  omega
end ShortSpider.Packed
