import ShortSpider.Certificate.PackedCorrection_003_000_008
namespace ShortSpider.Packed
theorem PackedCorrectionRow_003 : (List.range (3+5)).all (fun b=>Exact.linearCorrectionCase b 3)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 8
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_003_000_008 (b-0) (by omega)
  omega
end ShortSpider.Packed
