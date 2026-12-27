import ShortSpider.Certificate.PackedCorrection_024_000_029
namespace ShortSpider.Packed
theorem PackedCorrectionRow_024 : (List.range (24+5)).all (fun b=>Exact.linearCorrectionCase b 24)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 29
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_024_000_029 (b-0) (by omega)
  omega
end ShortSpider.Packed
