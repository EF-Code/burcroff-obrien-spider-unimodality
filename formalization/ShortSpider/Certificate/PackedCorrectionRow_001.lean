import ShortSpider.Certificate.PackedCorrection_001_000_006
namespace ShortSpider.Packed
theorem PackedCorrectionRow_001 : (List.range (1+5)).all (fun b=>Exact.linearCorrectionCase b 1)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 6
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_001_000_006 (b-0) (by omega)
  omega
end ShortSpider.Packed
