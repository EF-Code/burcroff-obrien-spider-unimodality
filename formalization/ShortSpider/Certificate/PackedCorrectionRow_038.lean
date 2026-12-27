import ShortSpider.Certificate.PackedCorrection_038_000_043
namespace ShortSpider.Packed
theorem PackedCorrectionRow_038 : (List.range (38+5)).all (fun b=>Exact.linearCorrectionCase b 38)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 43
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_038_000_043 (b-0) (by omega)
  omega
end ShortSpider.Packed
