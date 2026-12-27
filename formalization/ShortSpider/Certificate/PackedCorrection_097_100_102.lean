import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_097_100_102 : List Modes := [
  ⟨180,180,181,180⟩,
  ⟨181,181,181,181⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_097_100_102 : correctionsCheck 97 100 witness_097_100_102=true := by decide +kernel
theorem PackedCorrection_097_100_102 (i : Nat) (hi : i < 2) : Exact.linearCorrectionCase (100+i) 97=true :=
  correctionsCheck_sound 97 100 witness_097_100_102 cert_097_100_102 i (by rw [show witness_097_100_102.length=2 by decide]; exact hi)
end ShortSpider.Packed
