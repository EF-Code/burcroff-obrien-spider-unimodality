import ShortSpider.Certificate.PackedCorrection_067_000_072
namespace ShortSpider.Packed
theorem PackedCorrectionRow_067 : (List.range (67+5)).all (fun b=>Exact.linearCorrectionCase b 67)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 72
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_067_000_072 (b-0) (by omega)
  omega
end ShortSpider.Packed
