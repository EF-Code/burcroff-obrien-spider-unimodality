import ShortSpider.Certificate.PackedCorrection_075_000_080
namespace ShortSpider.Packed
theorem PackedCorrectionRow_075 : (List.range (75+5)).all (fun b=>Exact.linearCorrectionCase b 75)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 80
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_075_000_080 (b-0) (by omega)
  omega
end ShortSpider.Packed
