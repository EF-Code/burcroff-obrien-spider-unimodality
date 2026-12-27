import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_028_000_033 : List Modes := [
  ⟨33,33,33,0⟩,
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
  ⟨47,47,47,47⟩,
  ⟨47,48,48,48⟩,
  ⟨48,49,49,49⟩,
  ⟨49,49,49,49⟩,
  ⟨49,50,50,50⟩,
  ⟨50,51,51,51⟩,
  ⟨51,51,51,51⟩,
  ⟨51,52,52,52⟩,
  ⟨52,53,53,53⟩,
  ⟨53,53,53,53⟩,
  ⟨53,54,54,54⟩,
  ⟨54,55,55,55⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_028_000_033 : correctionsCheck 28 0 witness_028_000_033=true := by decide +kernel
theorem PackedCorrection_028_000_033 (i : Nat) (hi : i < 33) : Exact.linearCorrectionCase (0+i) 28=true :=
  correctionsCheck_sound 28 0 witness_028_000_033 cert_028_000_033 i (by rw [show witness_028_000_033.length=33 by decide]; exact hi)
end ShortSpider.Packed
