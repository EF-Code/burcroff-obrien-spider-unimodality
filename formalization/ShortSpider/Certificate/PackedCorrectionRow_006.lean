import ShortSpider.Certificate.PackedCorrection_006_000_011
namespace ShortSpider.Packed
theorem PackedCorrectionRow_006 : (List.range (6+5)).all (fun b=>Exact.linearCorrectionCase b 6)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 11
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_006_000_011 (b-0) (by omega)
  omega
end ShortSpider.Packed
