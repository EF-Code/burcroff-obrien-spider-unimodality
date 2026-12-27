import ShortSpider.Certificate.PackedCorrection_050_000_055
namespace ShortSpider.Packed
theorem PackedCorrectionRow_050 : (List.range (50+5)).all (fun b=>Exact.linearCorrectionCase b 50)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 55
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_050_000_055 (b-0) (by omega)
  omega
end ShortSpider.Packed
