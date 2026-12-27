import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_023_000_028 : List Modes := [
  ⟨27,27,28,0⟩,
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
  ⟨38,38,38,38⟩,
  ⟨38,39,39,39⟩,
  ⟨39,39,40,39⟩,
  ⟨40,40,40,40⟩,
  ⟨40,41,41,41⟩,
  ⟨41,41,42,41⟩,
  ⟨42,42,42,42⟩,
  ⟨42,43,43,43⟩,
  ⟨43,43,44,43⟩,
  ⟨44,44,44,44⟩,
  ⟨44,45,45,45⟩,
  ⟨45,45,46,45⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_023_000_028 : correctionsCheck 23 0 witness_023_000_028=true := by decide +kernel
theorem PackedCorrection_023_000_028 (i : Nat) (hi : i < 28) : Exact.linearCorrectionCase (0+i) 23=true :=
  correctionsCheck_sound 23 0 witness_023_000_028 cert_023_000_028 i (by rw [show witness_023_000_028.length=28 by decide]; exact hi)
end ShortSpider.Packed
