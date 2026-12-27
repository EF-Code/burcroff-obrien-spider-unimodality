import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_002_000_007 : List Modes := [
  ⟨3,3,3,0⟩,
  ⟨3,4,4,4⟩,
  ⟨4,4,5,4⟩,
  ⟨5,5,5,5⟩,
  ⟨5,6,6,6⟩,
  ⟨6,6,7,6⟩,
  ⟨7,7,7,7⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_002_000_007 : correctionsCheck 2 0 witness_002_000_007=true := by decide +kernel
theorem PackedCorrection_002_000_007 (i : Nat) (hi : i < 7) : Exact.linearCorrectionCase (0+i) 2=true :=
  correctionsCheck_sound 2 0 witness_002_000_007 cert_002_000_007 i (by simpa using hi)
end ShortSpider.Packed
