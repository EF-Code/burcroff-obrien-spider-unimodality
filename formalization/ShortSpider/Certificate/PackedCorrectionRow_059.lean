import ShortSpider.Certificate.PackedCorrection_059_000_064
namespace ShortSpider.Packed
theorem PackedCorrectionRow_059 : (List.range (59+5)).all (fun b=>Exact.linearCorrectionCase b 59)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 64
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_059_000_064 (b-0) (by omega)
  omega
end ShortSpider.Packed
