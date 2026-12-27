import ShortSpider.Certificate.PackedCorrection_077_000_082
namespace ShortSpider.Packed
theorem PackedCorrectionRow_077 : (List.range (77+5)).all (fun b=>Exact.linearCorrectionCase b 77)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 82
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_077_000_082 (b-0) (by omega)
  omega
end ShortSpider.Packed
