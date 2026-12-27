import ShortSpider.Certificate.PackedCorrection_086_000_091
namespace ShortSpider.Packed
theorem PackedCorrectionRow_086 : (List.range (86+5)).all (fun b=>Exact.linearCorrectionCase b 86)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 91
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_086_000_091 (b-0) (by omega)
  omega
end ShortSpider.Packed
