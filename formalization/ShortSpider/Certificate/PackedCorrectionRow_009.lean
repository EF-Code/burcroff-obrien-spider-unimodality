import ShortSpider.Certificate.PackedCorrection_009_000_014
namespace ShortSpider.Packed
theorem PackedCorrectionRow_009 : (List.range (9+5)).all (fun b=>Exact.linearCorrectionCase b 9)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 14
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_009_000_014 (b-0) (by omega)
  omega
end ShortSpider.Packed
