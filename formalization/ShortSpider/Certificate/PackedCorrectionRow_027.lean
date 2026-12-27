import ShortSpider.Certificate.PackedCorrection_027_000_032
namespace ShortSpider.Packed
theorem PackedCorrectionRow_027 : (List.range (27+5)).all (fun b=>Exact.linearCorrectionCase b 27)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 32
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_027_000_032 (b-0) (by omega)
  omega
end ShortSpider.Packed
