import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_003_000_008 : List Modes := [
  ⟨4,4,4,0⟩,
  ⟨4,5,5,5⟩,
  ⟨5,5,6,6⟩,
  ⟨6,6,6,6⟩,
  ⟨6,7,7,7⟩,
  ⟨7,7,8,8⟩,
  ⟨8,8,8,8⟩,
  ⟨8,9,9,9⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_003_000_008 : correctionsCheck 3 0 witness_003_000_008=true := by decide +kernel
theorem PackedCorrection_003_000_008 (i : Nat) (hi : i < 8) : Exact.linearCorrectionCase (0+i) 3=true :=
  correctionsCheck_sound 3 0 witness_003_000_008 cert_003_000_008 i (by simpa using hi)
end ShortSpider.Packed
