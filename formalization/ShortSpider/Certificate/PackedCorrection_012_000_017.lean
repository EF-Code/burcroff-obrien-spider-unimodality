import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_012_000_017 : List Modes := [
  ⟨14,14,15,0⟩,
  ⟨15,15,15,15⟩,
  ⟨15,16,16,16⟩,
  ⟨16,16,17,16⟩,
  ⟨17,17,17,17⟩,
  ⟨17,18,18,18⟩,
  ⟨18,19,19,18⟩,
  ⟨19,19,19,19⟩,
  ⟨19,20,20,20⟩,
  ⟨20,21,21,20⟩,
  ⟨21,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,23,23,22⟩,
  ⟨23,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,25,25,24⟩,
  ⟨25,25,25,25⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_012_000_017 : correctionsCheck 12 0 witness_012_000_017=true := by decide +kernel
theorem PackedCorrection_012_000_017 (i : Nat) (hi : i < 17) : Exact.linearCorrectionCase (0+i) 12=true :=
  correctionsCheck_sound 12 0 witness_012_000_017 cert_012_000_017 i (by simpa using hi)
end ShortSpider.Packed
