import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_039_000_044 : List Modes := [
  ⟨46,46,46,0⟩,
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
  ⟨60,60,60,60⟩,
  ⟨60,61,61,61⟩,
  ⟨61,61,62,61⟩,
  ⟨62,62,62,62⟩,
  ⟨62,63,63,63⟩,
  ⟨63,63,64,63⟩,
  ⟨64,64,64,64⟩,
  ⟨64,65,65,65⟩,
  ⟨65,65,66,65⟩,
  ⟨66,66,66,66⟩,
  ⟨66,67,67,67⟩,
  ⟨67,67,68,67⟩,
  ⟨68,68,68,68⟩,
  ⟨68,69,69,69⟩,
  ⟨69,69,70,69⟩,
  ⟨70,70,70,70⟩,
  ⟨70,71,71,71⟩,
  ⟨71,71,72,71⟩,
  ⟨72,72,72,72⟩,
  ⟨72,73,73,73⟩,
  ⟨73,73,74,73⟩,
  ⟨74,74,74,74⟩,
  ⟨74,75,75,75⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_039_000_044 : correctionsCheck 39 0 witness_039_000_044=true := by decide +kernel
theorem PackedCorrection_039_000_044 (i : Nat) (hi : i < 44) : Exact.linearCorrectionCase (0+i) 39=true :=
  correctionsCheck_sound 39 0 witness_039_000_044 cert_039_000_044 i (by rw [show witness_039_000_044.length=44 by decide]; exact hi)
end ShortSpider.Packed
