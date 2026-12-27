import ShortSpider.Certificate.PackedCorrection_016_000_021
namespace ShortSpider.Packed
theorem PackedCorrectionRow_016 : (List.range (16+5)).all (fun b=>Exact.linearCorrectionCase b 16)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 21
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_016_000_021 (b-0) (by omega)
  omega
end ShortSpider.Packed
