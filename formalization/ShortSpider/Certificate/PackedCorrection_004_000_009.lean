import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_004_000_009 : List Modes := [
  ⟨5,5,6,0⟩,
  ⟨6,6,6,6⟩,
  ⟨6,7,7,7⟩,
  ⟨7,7,8,7⟩,
  ⟨8,8,8,8⟩,
  ⟨8,9,9,9⟩,
  ⟨9,9,10,9⟩,
  ⟨10,10,10,10⟩,
  ⟨10,11,11,11⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_004_000_009 : correctionsCheck 4 0 witness_004_000_009=true := by decide +kernel
theorem PackedCorrection_004_000_009 (i : Nat) (hi : i < 9) : Exact.linearCorrectionCase (0+i) 4=true :=
  correctionsCheck_sound 4 0 witness_004_000_009 cert_004_000_009 i (by simpa using hi)
end ShortSpider.Packed
