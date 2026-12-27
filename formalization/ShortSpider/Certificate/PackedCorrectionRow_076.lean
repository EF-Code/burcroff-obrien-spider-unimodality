import ShortSpider.Certificate.PackedCorrection_076_000_081
namespace ShortSpider.Packed
theorem PackedCorrectionRow_076 : (List.range (76+5)).all (fun b=>Exact.linearCorrectionCase b 76)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 81
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_076_000_081 (b-0) (by omega)
  omega
end ShortSpider.Packed
