import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_096_100_101 : List Modes := [
  ⟨179,179,179,179⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_096_100_101 : correctionsCheck 96 100 witness_096_100_101=true := by decide +kernel
theorem PackedCorrection_096_100_101 (i : Nat) (hi : i < 1) : Exact.linearCorrectionCase (100+i) 96=true :=
  correctionsCheck_sound 96 100 witness_096_100_101 cert_096_100_101 i (by rw [show witness_096_100_101.length=1 by decide]; exact hi)
end ShortSpider.Packed
