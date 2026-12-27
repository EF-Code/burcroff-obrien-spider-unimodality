import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_011_000_016 : List Modes := [
  ⟨13,13,13,0⟩,
  ⟨13,14,14,14⟩,
  ⟨14,15,15,15⟩,
  ⟨15,15,15,15⟩,
  ⟨15,16,16,16⟩,
  ⟨16,17,17,17⟩,
  ⟨17,17,17,17⟩,
  ⟨17,18,18,18⟩,
  ⟨18,19,19,19⟩,
  ⟨19,19,19,19⟩,
  ⟨19,20,20,20⟩,
  ⟨20,21,21,21⟩,
  ⟨21,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,23,23,23⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_011_000_016 : correctionsCheck 11 0 witness_011_000_016=true := by decide +kernel
theorem PackedCorrection_011_000_016 (i : Nat) (hi : i < 16) : Exact.linearCorrectionCase (0+i) 11=true :=
  correctionsCheck_sound 11 0 witness_011_000_016 cert_011_000_016 i (by simpa using hi)
end ShortSpider.Packed
