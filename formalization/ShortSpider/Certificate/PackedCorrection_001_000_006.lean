import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_001_000_006 : List Modes := [
  ⟨1,2,2,0⟩,
  ⟨2,3,3,3⟩,
  ⟨3,3,4,3⟩,
  ⟨4,4,4,4⟩,
  ⟨4,5,5,5⟩,
  ⟨5,5,6,5⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_001_000_006 : correctionsCheck 1 0 witness_001_000_006=true := by decide +kernel
theorem PackedCorrection_001_000_006 (i : Nat) (hi : i < 6) : Exact.linearCorrectionCase (0+i) 1=true :=
  correctionsCheck_sound 1 0 witness_001_000_006 cert_001_000_006 i (by simpa using hi)
end ShortSpider.Packed
