import ShortSpider.Certificate.PackedCorrection_032_000_037
namespace ShortSpider.Packed
theorem PackedCorrectionRow_032 : (List.range (32+5)).all (fun b=>Exact.linearCorrectionCase b 32)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 37
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_032_000_037 (b-0) (by omega)
  omega
end ShortSpider.Packed
