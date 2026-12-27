import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_013_000_018 : List Modes := [
  ⟨15,16,16,0⟩,
  ⟨16,16,16,16⟩,
  ⟨16,17,17,17⟩,
  ⟨17,18,18,18⟩,
  ⟨18,18,18,18⟩,
  ⟨18,19,19,19⟩,
  ⟨19,20,20,20⟩,
  ⟨20,20,20,20⟩,
  ⟨20,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,26,26,26⟩,
  ⟨26,26,26,26⟩,
  ⟨26,27,27,27⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_013_000_018 : correctionsCheck 13 0 witness_013_000_018=true := by decide +kernel
theorem PackedCorrection_013_000_018 (i : Nat) (hi : i < 18) : Exact.linearCorrectionCase (0+i) 13=true :=
  correctionsCheck_sound 13 0 witness_013_000_018 cert_013_000_018 i (by simpa using hi)
end ShortSpider.Packed
