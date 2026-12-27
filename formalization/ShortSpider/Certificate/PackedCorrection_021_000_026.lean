import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_021_000_026 : List Modes := [
  ⟨25,25,25,0⟩,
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
  ⟨34,34,35,34⟩,
  ⟨35,35,35,35⟩,
  ⟨35,36,36,36⟩,
  ⟨36,36,37,36⟩,
  ⟨37,37,37,37⟩,
  ⟨37,38,38,38⟩,
  ⟨38,38,39,38⟩,
  ⟨39,39,39,39⟩,
  ⟨39,40,40,40⟩,
  ⟨40,40,41,40⟩,
  ⟨41,41,41,41⟩,
  ⟨41,42,42,42⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_021_000_026 : correctionsCheck 21 0 witness_021_000_026=true := by decide +kernel
theorem PackedCorrection_021_000_026 (i : Nat) (hi : i < 26) : Exact.linearCorrectionCase (0+i) 21=true :=
  correctionsCheck_sound 21 0 witness_021_000_026 cert_021_000_026 i (by rw [show witness_021_000_026.length=26 by decide]; exact hi)
end ShortSpider.Packed
