import ShortSpider.Certificate.PackedCorrection_057_000_062
namespace ShortSpider.Packed
theorem PackedCorrectionRow_057 : (List.range (57+5)).all (fun b=>Exact.linearCorrectionCase b 57)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 62
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_057_000_062 (b-0) (by omega)
  omega
end ShortSpider.Packed
