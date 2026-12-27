import ShortSpider.Certificate.PackedCorrection_053_000_058
namespace ShortSpider.Packed
theorem PackedCorrectionRow_053 : (List.range (53+5)).all (fun b=>Exact.linearCorrectionCase b 53)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 58
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_053_000_058 (b-0) (by omega)
  omega
end ShortSpider.Packed
