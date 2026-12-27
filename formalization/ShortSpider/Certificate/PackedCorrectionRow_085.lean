import ShortSpider.Certificate.PackedCorrection_085_000_090
namespace ShortSpider.Packed
theorem PackedCorrectionRow_085 : (List.range (85+5)).all (fun b=>Exact.linearCorrectionCase b 85)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 90
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_085_000_090 (b-0) (by omega)
  omega
end ShortSpider.Packed
