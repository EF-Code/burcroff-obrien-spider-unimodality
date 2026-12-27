import ShortSpider.Certificate.PackedCorrection_030_000_035
namespace ShortSpider.Packed
theorem PackedCorrectionRow_030 : (List.range (30+5)).all (fun b=>Exact.linearCorrectionCase b 30)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 35
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_030_000_035 (b-0) (by omega)
  omega
end ShortSpider.Packed
