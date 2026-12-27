import ShortSpider.Certificate.PackedCorrection_058_000_063
namespace ShortSpider.Packed
theorem PackedCorrectionRow_058 : (List.range (58+5)).all (fun b=>Exact.linearCorrectionCase b 58)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 63
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_058_000_063 (b-0) (by omega)
  omega
end ShortSpider.Packed
