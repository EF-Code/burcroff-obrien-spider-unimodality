import ShortSpider.Certificate.PackedCorrection_073_000_078
namespace ShortSpider.Packed
theorem PackedCorrectionRow_073 : (List.range (73+5)).all (fun b=>Exact.linearCorrectionCase b 73)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 78
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_073_000_078 (b-0) (by omega)
  omega
end ShortSpider.Packed
