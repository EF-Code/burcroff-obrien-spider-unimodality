import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_016_000_021 : List Modes := [
  ⟨19,19,19,0⟩,
  ⟨19,20,20,20⟩,
  ⟨20,21,21,20⟩,
  ⟨21,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,25,25,25⟩,
  ⟨25,26,26,26⟩,
  ⟨26,27,27,27⟩,
  ⟨27,27,27,27⟩,
  ⟨27,28,28,28⟩,
  ⟨28,29,29,29⟩,
  ⟨29,29,29,29⟩,
  ⟨29,30,30,30⟩,
  ⟨30,31,31,31⟩,
  ⟨31,31,31,31⟩,
  ⟨31,32,32,32⟩,
  ⟨32,33,33,33⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_016_000_021 : correctionsCheck 16 0 witness_016_000_021=true := by decide +kernel
theorem PackedCorrection_016_000_021 (i : Nat) (hi : i < 21) : Exact.linearCorrectionCase (0+i) 16=true :=
  correctionsCheck_sound 16 0 witness_016_000_021 cert_016_000_021 i (by simpa using hi)
end ShortSpider.Packed
