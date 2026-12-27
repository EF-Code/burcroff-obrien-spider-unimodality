import ShortSpider.Certificate.PackedCorrection_071_000_076
namespace ShortSpider.Packed
theorem PackedCorrectionRow_071 : (List.range (71+5)).all (fun b=>Exact.linearCorrectionCase b 71)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 76
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_071_000_076 (b-0) (by omega)
  omega
end ShortSpider.Packed
