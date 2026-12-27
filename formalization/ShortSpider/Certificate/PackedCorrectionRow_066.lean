import ShortSpider.Certificate.PackedCorrection_066_000_071
namespace ShortSpider.Packed
theorem PackedCorrectionRow_066 : (List.range (66+5)).all (fun b=>Exact.linearCorrectionCase b 66)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 71
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_066_000_071 (b-0) (by omega)
  omega
end ShortSpider.Packed
