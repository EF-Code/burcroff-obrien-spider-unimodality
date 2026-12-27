import ShortSpider.Certificate.PackedCorrection_020_000_025
namespace ShortSpider.Packed
theorem PackedCorrectionRow_020 : (List.range (20+5)).all (fun b=>Exact.linearCorrectionCase b 20)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 25
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_020_000_025 (b-0) (by omega)
  omega
end ShortSpider.Packed
