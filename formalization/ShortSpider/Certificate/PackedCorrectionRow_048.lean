import ShortSpider.Certificate.PackedCorrection_048_000_053
namespace ShortSpider.Packed
theorem PackedCorrectionRow_048 : (List.range (48+5)).all (fun b=>Exact.linearCorrectionCase b 48)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 53
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_048_000_053 (b-0) (by omega)
  omega
end ShortSpider.Packed
