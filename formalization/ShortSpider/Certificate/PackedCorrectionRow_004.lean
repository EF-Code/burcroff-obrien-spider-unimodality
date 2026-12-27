import ShortSpider.Certificate.PackedCorrection_004_000_009
namespace ShortSpider.Packed
theorem PackedCorrectionRow_004 : (List.range (4+5)).all (fun b=>Exact.linearCorrectionCase b 4)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 9
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_004_000_009 (b-0) (by omega)
  omega
end ShortSpider.Packed
