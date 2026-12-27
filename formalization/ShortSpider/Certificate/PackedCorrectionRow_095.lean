import ShortSpider.Certificate.PackedCorrection_095_000_100
namespace ShortSpider.Packed
theorem PackedCorrectionRow_095 : (List.range (95+5)).all (fun b=>Exact.linearCorrectionCase b 95)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 100
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_095_000_100 (b-0) (by omega)
  omega
end ShortSpider.Packed
