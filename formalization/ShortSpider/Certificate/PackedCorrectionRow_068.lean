import ShortSpider.Certificate.PackedCorrection_068_000_073
namespace ShortSpider.Packed
theorem PackedCorrectionRow_068 : (List.range (68+5)).all (fun b=>Exact.linearCorrectionCase b 68)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 73
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_068_000_073 (b-0) (by omega)
  omega
end ShortSpider.Packed
