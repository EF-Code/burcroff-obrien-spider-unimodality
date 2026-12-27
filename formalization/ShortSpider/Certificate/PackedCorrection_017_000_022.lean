import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_017_000_022 : List Modes := [
  ⟨20,20,20,0⟩,
  ⟨20,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,22,23,22⟩,
  ⟨23,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,24,25,24⟩,
  ⟨25,25,25,25⟩,
  ⟨25,26,26,26⟩,
  ⟨26,26,27,26⟩,
  ⟨27,27,27,27⟩,
  ⟨27,28,28,28⟩,
  ⟨28,28,29,28⟩,
  ⟨29,29,29,29⟩,
  ⟨29,30,30,30⟩,
  ⟨30,30,31,30⟩,
  ⟨31,31,31,31⟩,
  ⟨31,32,32,32⟩,
  ⟨32,32,33,32⟩,
  ⟨33,33,33,33⟩,
  ⟨33,34,34,34⟩,
  ⟨34,34,35,34⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_017_000_022 : correctionsCheck 17 0 witness_017_000_022=true := by decide +kernel
theorem PackedCorrection_017_000_022 (i : Nat) (hi : i < 22) : Exact.linearCorrectionCase (0+i) 17=true :=
  correctionsCheck_sound 17 0 witness_017_000_022 cert_017_000_022 i (by simpa using hi)
end ShortSpider.Packed
