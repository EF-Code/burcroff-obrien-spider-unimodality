import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_014_000_019 : List Modes := [
  ⟨16,17,17,0⟩,
  ⟨17,18,18,17⟩,
  ⟨18,18,18,18⟩,
  ⟨18,19,19,19⟩,
  ⟨19,20,20,19⟩,
  ⟨20,20,20,20⟩,
  ⟨20,21,21,21⟩,
  ⟨21,22,22,21⟩,
  ⟨22,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,24,24,23⟩,
  ⟨24,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,26,26,26⟩,
  ⟨26,26,26,26⟩,
  ⟨26,27,27,27⟩,
  ⟨27,28,28,28⟩,
  ⟨28,28,28,28⟩,
  ⟨28,29,29,29⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_014_000_019 : correctionsCheck 14 0 witness_014_000_019=true := by decide +kernel
theorem PackedCorrection_014_000_019 (i : Nat) (hi : i < 19) : Exact.linearCorrectionCase (0+i) 14=true :=
  correctionsCheck_sound 14 0 witness_014_000_019 cert_014_000_019 i (by simpa using hi)
end ShortSpider.Packed
