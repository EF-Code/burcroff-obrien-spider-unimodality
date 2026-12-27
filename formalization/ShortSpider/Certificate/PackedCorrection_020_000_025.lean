import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_020_000_025 : List Modes := [
  ⟨23,24,24,0⟩,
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
  ⟨32,33,33,33⟩,
  ⟨33,33,33,33⟩,
  ⟨33,34,34,34⟩,
  ⟨34,35,35,35⟩,
  ⟨35,35,35,35⟩,
  ⟨35,36,36,36⟩,
  ⟨36,37,37,37⟩,
  ⟨37,37,37,37⟩,
  ⟨37,38,38,38⟩,
  ⟨38,39,39,39⟩,
  ⟨39,39,39,39⟩,
  ⟨39,40,40,40⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_020_000_025 : correctionsCheck 20 0 witness_020_000_025=true := by decide +kernel
theorem PackedCorrection_020_000_025 (i : Nat) (hi : i < 25) : Exact.linearCorrectionCase (0+i) 20=true :=
  correctionsCheck_sound 20 0 witness_020_000_025 cert_020_000_025 i (by simpa using hi)
end ShortSpider.Packed
