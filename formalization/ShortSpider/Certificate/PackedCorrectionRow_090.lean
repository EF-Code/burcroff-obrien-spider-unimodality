import ShortSpider.Certificate.PackedCorrection_090_000_095
namespace ShortSpider.Packed
theorem PackedCorrectionRow_090 : (List.range (90+5)).all (fun b=>Exact.linearCorrectionCase b 90)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 95
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_090_000_095 (b-0) (by omega)
  omega
end ShortSpider.Packed
