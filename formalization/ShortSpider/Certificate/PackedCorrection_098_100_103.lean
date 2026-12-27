import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_098_100_103 : List Modes := [
  ⟨181,182,182,182⟩,
  ⟨182,182,182,182⟩,
  ⟨182,183,183,183⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_098_100_103 : correctionsCheck 98 100 witness_098_100_103=true := by decide +kernel
theorem PackedCorrection_098_100_103 (i : Nat) (hi : i < 3) : Exact.linearCorrectionCase (100+i) 98=true :=
  correctionsCheck_sound 98 100 witness_098_100_103 cert_098_100_103 i (by rw [show witness_098_100_103.length=3 by decide]; exact hi)
end ShortSpider.Packed
