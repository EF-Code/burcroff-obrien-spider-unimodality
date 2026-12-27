import ShortSpider.Certificate.PackedCorrection_069_000_074
namespace ShortSpider.Packed
theorem PackedCorrectionRow_069 : (List.range (69+5)).all (fun b=>Exact.linearCorrectionCase b 69)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 74
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_069_000_074 (b-0) (by omega)
  omega
end ShortSpider.Packed
