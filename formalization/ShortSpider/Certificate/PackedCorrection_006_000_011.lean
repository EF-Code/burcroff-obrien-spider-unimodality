import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_006_000_011 : List Modes := [
  ⟨7,7,8,0⟩,
  ⟨8,8,8,8⟩,
  ⟨8,9,9,9⟩,
  ⟨9,9,10,10⟩,
  ⟨10,10,10,10⟩,
  ⟨10,11,11,11⟩,
  ⟨11,12,12,12⟩,
  ⟨12,12,12,12⟩,
  ⟨12,13,13,13⟩,
  ⟨13,14,14,14⟩,
  ⟨14,14,14,14⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_006_000_011 : correctionsCheck 6 0 witness_006_000_011=true := by decide +kernel
theorem PackedCorrection_006_000_011 (i : Nat) (hi : i < 11) : Exact.linearCorrectionCase (0+i) 6=true :=
  correctionsCheck_sound 6 0 witness_006_000_011 cert_006_000_011 i (by simpa using hi)
end ShortSpider.Packed
