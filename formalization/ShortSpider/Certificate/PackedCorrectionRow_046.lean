import ShortSpider.Certificate.PackedCorrection_046_000_051
namespace ShortSpider.Packed
theorem PackedCorrectionRow_046 : (List.range (46+5)).all (fun b=>Exact.linearCorrectionCase b 46)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 51
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_046_000_051 (b-0) (by omega)
  omega
end ShortSpider.Packed
