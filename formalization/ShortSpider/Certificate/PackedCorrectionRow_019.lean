import ShortSpider.Certificate.PackedCorrection_019_000_024
namespace ShortSpider.Packed
theorem PackedCorrectionRow_019 : (List.range (19+5)).all (fun b=>Exact.linearCorrectionCase b 19)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 24
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_019_000_024 (b-0) (by omega)
  omega
end ShortSpider.Packed
