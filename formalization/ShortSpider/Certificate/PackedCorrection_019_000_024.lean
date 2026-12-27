import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_019_000_024 : List Modes := [
  ⟨22,23,23,0⟩,
  ⟨23,23,24,23⟩,
  ⟨24,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,25,26,25⟩,
  ⟨26,26,26,26⟩,
  ⟨26,27,27,27⟩,
  ⟨27,27,28,27⟩,
  ⟨28,28,28,28⟩,
  ⟨28,29,29,29⟩,
  ⟨29,29,30,29⟩,
  ⟨30,30,30,30⟩,
  ⟨30,31,31,31⟩,
  ⟨31,31,32,31⟩,
  ⟨32,32,32,32⟩,
  ⟨32,33,33,33⟩,
  ⟨33,33,34,33⟩,
  ⟨34,34,34,34⟩,
  ⟨34,35,35,35⟩,
  ⟨35,35,36,35⟩,
  ⟨36,36,36,36⟩,
  ⟨36,37,37,37⟩,
  ⟨37,37,38,37⟩,
  ⟨38,38,38,38⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_019_000_024 : correctionsCheck 19 0 witness_019_000_024=true := by decide +kernel
theorem PackedCorrection_019_000_024 (i : Nat) (hi : i < 24) : Exact.linearCorrectionCase (0+i) 19=true :=
  correctionsCheck_sound 19 0 witness_019_000_024 cert_019_000_024 i (by simpa using hi)
end ShortSpider.Packed
