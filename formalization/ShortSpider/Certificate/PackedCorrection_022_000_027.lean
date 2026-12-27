import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_022_000_027 : List Modes := [
  ⟨26,26,26,0⟩,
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
  ⟨36,36,36,36⟩,
  ⟨36,37,37,37⟩,
  ⟨37,38,38,38⟩,
  ⟨38,38,38,38⟩,
  ⟨38,39,39,39⟩,
  ⟨39,40,40,40⟩,
  ⟨40,40,40,40⟩,
  ⟨40,41,41,41⟩,
  ⟨41,42,42,42⟩,
  ⟨42,42,42,42⟩,
  ⟨42,43,43,43⟩,
  ⟨43,44,44,44⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_022_000_027 : correctionsCheck 22 0 witness_022_000_027=true := by decide +kernel
theorem PackedCorrection_022_000_027 (i : Nat) (hi : i < 27) : Exact.linearCorrectionCase (0+i) 22=true :=
  correctionsCheck_sound 22 0 witness_022_000_027 cert_022_000_027 i (by rw [show witness_022_000_027.length=27 by decide]; exact hi)
end ShortSpider.Packed
