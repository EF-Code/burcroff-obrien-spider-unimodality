import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_009_000_014 : List Modes := [
  ⟨10,11,11,0⟩,
  ⟨11,12,12,12⟩,
  ⟨12,12,12,12⟩,
  ⟨12,13,13,13⟩,
  ⟨13,14,14,14⟩,
  ⟨14,14,14,14⟩,
  ⟨14,15,15,15⟩,
  ⟨15,16,16,16⟩,
  ⟨16,16,17,16⟩,
  ⟨17,17,17,17⟩,
  ⟨17,18,18,18⟩,
  ⟨18,18,19,18⟩,
  ⟨19,19,19,19⟩,
  ⟨19,20,20,20⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_009_000_014 : correctionsCheck 9 0 witness_009_000_014=true := by decide +kernel
theorem PackedCorrection_009_000_014 (i : Nat) (hi : i < 14) : Exact.linearCorrectionCase (0+i) 9=true :=
  correctionsCheck_sound 9 0 witness_009_000_014 cert_009_000_014 i (by simpa using hi)
end ShortSpider.Packed
