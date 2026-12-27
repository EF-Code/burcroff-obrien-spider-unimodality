import ShortSpider.Certificate.PackedCorrection_036_000_041
namespace ShortSpider.Packed
theorem PackedCorrectionRow_036 : (List.range (36+5)).all (fun b=>Exact.linearCorrectionCase b 36)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 41
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_036_000_041 (b-0) (by omega)
  omega
end ShortSpider.Packed
