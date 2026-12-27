import ShortSpider.Certificate.PackedCorrection_043_000_048
namespace ShortSpider.Packed
theorem PackedCorrectionRow_043 : (List.range (43+5)).all (fun b=>Exact.linearCorrectionCase b 43)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 48
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_043_000_048 (b-0) (by omega)
  omega
end ShortSpider.Packed
