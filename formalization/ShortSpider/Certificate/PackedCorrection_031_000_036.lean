import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_031_000_036 : List Modes := [
  ⟨36,37,37,0⟩,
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
  ⟨52,53,53,53⟩,
  ⟨53,53,54,53⟩,
  ⟨54,54,54,54⟩,
  ⟨54,55,55,55⟩,
  ⟨55,55,56,55⟩,
  ⟨56,56,56,56⟩,
  ⟨56,57,57,57⟩,
  ⟨57,57,58,57⟩,
  ⟨58,58,58,58⟩,
  ⟨58,59,59,59⟩,
  ⟨59,59,60,59⟩,
  ⟨60,60,60,60⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_031_000_036 : correctionsCheck 31 0 witness_031_000_036=true := by decide +kernel
theorem PackedCorrection_031_000_036 (i : Nat) (hi : i < 36) : Exact.linearCorrectionCase (0+i) 31=true :=
  correctionsCheck_sound 31 0 witness_031_000_036 cert_031_000_036 i (by rw [show witness_031_000_036.length=36 by decide]; exact hi)
end ShortSpider.Packed
