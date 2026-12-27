import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_027_000_032 : List Modes := [
  ⟨32,32,32,0⟩,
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
  ⟨45,45,46,45⟩,
  ⟨46,46,46,46⟩,
  ⟨46,47,47,47⟩,
  ⟨47,47,48,47⟩,
  ⟨48,48,48,48⟩,
  ⟨48,49,49,49⟩,
  ⟨49,49,50,49⟩,
  ⟨50,50,50,50⟩,
  ⟨50,51,51,51⟩,
  ⟨51,51,52,51⟩,
  ⟨52,52,52,52⟩,
  ⟨52,53,53,53⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_027_000_032 : correctionsCheck 27 0 witness_027_000_032=true := by decide +kernel
theorem PackedCorrection_027_000_032 (i : Nat) (hi : i < 32) : Exact.linearCorrectionCase (0+i) 27=true :=
  correctionsCheck_sound 27 0 witness_027_000_032 cert_027_000_032 i (by rw [show witness_027_000_032.length=32 by decide]; exact hi)
end ShortSpider.Packed
