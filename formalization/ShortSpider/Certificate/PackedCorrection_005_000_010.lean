import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_005_000_010 : List Modes := [
  ⟨6,6,7,0⟩,
  ⟨7,7,7,7⟩,
  ⟨7,8,8,8⟩,
  ⟨8,8,9,8⟩,
  ⟨9,9,9,9⟩,
  ⟨9,10,10,10⟩,
  ⟨10,10,11,10⟩,
  ⟨11,11,11,11⟩,
  ⟨11,12,12,12⟩,
  ⟨12,12,13,12⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_005_000_010 : correctionsCheck 5 0 witness_005_000_010=true := by decide +kernel
theorem PackedCorrection_005_000_010 (i : Nat) (hi : i < 10) : Exact.linearCorrectionCase (0+i) 5=true :=
  correctionsCheck_sound 5 0 witness_005_000_010 cert_005_000_010 i (by simpa using hi)
end ShortSpider.Packed
