import ShortSpider.Certificate.PackedCorrection_044_000_049
namespace ShortSpider.Packed
theorem PackedCorrectionRow_044 : (List.range (44+5)).all (fun b=>Exact.linearCorrectionCase b 44)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 49
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_044_000_049 (b-0) (by omega)
  omega
end ShortSpider.Packed
