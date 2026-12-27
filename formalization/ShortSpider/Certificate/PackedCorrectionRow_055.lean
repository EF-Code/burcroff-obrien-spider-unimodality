import ShortSpider.Certificate.PackedCorrection_055_000_060
namespace ShortSpider.Packed
theorem PackedCorrectionRow_055 : (List.range (55+5)).all (fun b=>Exact.linearCorrectionCase b 55)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 60
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_055_000_060 (b-0) (by omega)
  omega
end ShortSpider.Packed
