import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_038_000_043 : List Modes := [
  ⟨44,45,45,0⟩,
  ⟨45,46,46,46⟩,
  ⟨46,46,46,46⟩,
  ⟨46,47,47,47⟩,
  ⟨47,48,48,48⟩,
  ⟨48,48,48,48⟩,
  ⟨48,49,49,49⟩,
  ⟨49,50,50,50⟩,
  ⟨50,50,50,50⟩,
  ⟨50,51,51,51⟩,
  ⟨51,52,52,52⟩,
  ⟨52,52,52,52⟩,
  ⟨52,53,53,53⟩,
  ⟨53,54,54,54⟩,
  ⟨54,54,54,54⟩,
  ⟨54,55,55,55⟩,
  ⟨55,56,56,56⟩,
  ⟨56,56,56,56⟩,
  ⟨56,57,57,57⟩,
  ⟨57,58,58,58⟩,
  ⟨58,58,58,58⟩,
  ⟨58,59,59,59⟩,
  ⟨59,60,60,60⟩,
  ⟨60,60,60,60⟩,
  ⟨60,61,61,61⟩,
  ⟨61,62,62,62⟩,
  ⟨62,62,62,62⟩,
  ⟨62,63,63,63⟩,
  ⟨63,64,64,64⟩,
  ⟨64,64,64,64⟩,
  ⟨64,65,65,65⟩,
  ⟨65,66,66,66⟩,
  ⟨66,66,66,66⟩,
  ⟨66,67,67,67⟩,
  ⟨67,68,68,68⟩,
  ⟨68,68,68,68⟩,
  ⟨68,69,69,69⟩,
  ⟨69,70,70,70⟩,
  ⟨70,70,70,70⟩,
  ⟨70,71,71,71⟩,
  ⟨71,72,72,72⟩,
  ⟨72,72,72,72⟩,
  ⟨72,73,73,73⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_038_000_043 : correctionsCheck 38 0 witness_038_000_043=true := by decide +kernel
theorem PackedCorrection_038_000_043 (i : Nat) (hi : i < 43) : Exact.linearCorrectionCase (0+i) 38=true :=
  correctionsCheck_sound 38 0 witness_038_000_043 cert_038_000_043 i (by rw [show witness_038_000_043.length=43 by decide]; exact hi)
end ShortSpider.Packed
