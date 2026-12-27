import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_018_000_023 : List Modes := [
  ⟨21,22,22,0⟩,
  ⟨22,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,26,26,26⟩,
  ⟨26,26,26,26⟩,
  ⟨26,27,27,27⟩,
  ⟨27,28,28,28⟩,
  ⟨28,28,28,28⟩,
  ⟨28,29,29,29⟩,
  ⟨29,30,30,30⟩,
  ⟨30,30,30,30⟩,
  ⟨30,31,31,31⟩,
  ⟨31,32,32,32⟩,
  ⟨32,32,32,32⟩,
  ⟨32,33,33,33⟩,
  ⟨33,34,34,34⟩,
  ⟨34,34,34,34⟩,
  ⟨34,35,35,35⟩,
  ⟨35,36,36,36⟩,
  ⟨36,36,36,36⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_018_000_023 : correctionsCheck 18 0 witness_018_000_023=true := by decide +kernel
theorem PackedCorrection_018_000_023 (i : Nat) (hi : i < 23) : Exact.linearCorrectionCase (0+i) 18=true :=
  correctionsCheck_sound 18 0 witness_018_000_023 cert_018_000_023 i (by simpa using hi)
end ShortSpider.Packed
