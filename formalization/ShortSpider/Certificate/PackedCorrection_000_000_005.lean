import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_000_000_005 : List Modes := [
  ⟨0,1,1,0⟩,
  ⟨1,1,2,1⟩,
  ⟨2,2,3,2⟩,
  ⟨3,3,3,3⟩,
  ⟨3,3,4,4⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_000_000_005 : correctionsCheck 0 0 witness_000_000_005=true := by decide +kernel
theorem PackedCorrection_000_000_005 (i : Nat) (hi : i < 5) : Exact.linearCorrectionCase (0+i) 0=true :=
  correctionsCheck_sound 0 0 witness_000_000_005 cert_000_000_005 i (by simpa using hi)
end ShortSpider.Packed
