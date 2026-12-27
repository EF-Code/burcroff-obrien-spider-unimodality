import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_024_000_029 : List Modes := [
  ⟨28,29,29,0⟩,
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
  ⟨39,40,40,40⟩,
  ⟨40,41,41,41⟩,
  ⟨41,41,41,41⟩,
  ⟨41,42,42,42⟩,
  ⟨42,43,43,43⟩,
  ⟨43,43,43,43⟩,
  ⟨43,44,44,44⟩,
  ⟨44,45,45,45⟩,
  ⟨45,45,45,45⟩,
  ⟨45,46,46,46⟩,
  ⟨46,47,47,47⟩,
  ⟨47,47,47,47⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_024_000_029 : correctionsCheck 24 0 witness_024_000_029=true := by decide +kernel
theorem PackedCorrection_024_000_029 (i : Nat) (hi : i < 29) : Exact.linearCorrectionCase (0+i) 24=true :=
  correctionsCheck_sound 24 0 witness_024_000_029 cert_024_000_029 i (by rw [show witness_024_000_029.length=29 by decide]; exact hi)
end ShortSpider.Packed
