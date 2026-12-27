import ShortSpider.Certificate.PackedCorrection_091_000_096
namespace ShortSpider.Packed
theorem PackedCorrectionRow_091 : (List.range (91+5)).all (fun b=>Exact.linearCorrectionCase b 91)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 96
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_091_000_096 (b-0) (by omega)
  omega
end ShortSpider.Packed
