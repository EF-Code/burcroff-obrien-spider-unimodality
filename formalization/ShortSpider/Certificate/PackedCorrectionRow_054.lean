import ShortSpider.Certificate.PackedCorrection_054_000_059
namespace ShortSpider.Packed
theorem PackedCorrectionRow_054 : (List.range (54+5)).all (fun b=>Exact.linearCorrectionCase b 54)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 59
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_054_000_059 (b-0) (by omega)
  omega
end ShortSpider.Packed
