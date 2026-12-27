import ShortSpider.Certificate.PackedCorrection_083_000_088
namespace ShortSpider.Packed
theorem PackedCorrectionRow_083 : (List.range (83+5)).all (fun b=>Exact.linearCorrectionCase b 83)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  by_cases h0 : b < 88
  · have he : 0+(b-0)=b := by omega
    rw [← he]
    exact PackedCorrection_083_000_088 (b-0) (by omega)
  omega
end ShortSpider.Packed
