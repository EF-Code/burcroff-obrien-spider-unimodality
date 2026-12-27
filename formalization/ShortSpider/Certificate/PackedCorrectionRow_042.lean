import ShortSpider.Certificate.PackedCorrection_042_000_047
namespace ShortSpider.Packed
theorem PackedCorrectionRow_042 : (List.range (42+5)).all (fun b=>Exact.linearCorrectionCase b 42)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 47
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_042_000_047 (b-0) (by omega)
  omega
end ShortSpider.Packed
