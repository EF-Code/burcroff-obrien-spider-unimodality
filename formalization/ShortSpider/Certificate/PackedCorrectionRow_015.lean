import ShortSpider.Certificate.PackedCorrection_015_000_020
namespace ShortSpider.Packed
theorem PackedCorrectionRow_015 : (List.range (15+5)).all (fun b=>Exact.linearCorrectionCase b 15)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 20
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_015_000_020 (b-0) (by omega)
  omega
end ShortSpider.Packed
