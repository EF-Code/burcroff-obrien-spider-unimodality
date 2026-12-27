import ShortSpider.Certificate.PackedCorrection_022_000_027
namespace ShortSpider.Packed
theorem PackedCorrectionRow_022 : (List.range (22+5)).all (fun b=>Exact.linearCorrectionCase b 22)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 27
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_022_000_027 (b-0) (by omega)
  omega
end ShortSpider.Packed
