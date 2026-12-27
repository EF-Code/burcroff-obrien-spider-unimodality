import ShortSpider.Certificate.PackedCorrection_000_000_005
namespace ShortSpider.Packed
theorem PackedCorrectionRow_000 : (List.range (0+5)).all (fun b=>Exact.linearCorrectionCase b 0)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 5
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_000_000_005 (b-0) (by omega)
  omega
end ShortSpider.Packed
