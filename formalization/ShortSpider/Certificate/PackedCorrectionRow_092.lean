import ShortSpider.Certificate.PackedCorrection_092_000_097
namespace ShortSpider.Packed
theorem PackedCorrectionRow_092 : (List.range (92+5)).all (fun b=>Exact.linearCorrectionCase b 92)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 97
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_092_000_097 (b-0) (by omega)
  omega
end ShortSpider.Packed
