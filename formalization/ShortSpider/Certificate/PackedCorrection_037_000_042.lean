import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_037_000_042 : List Modes := [
  ⟨43,44,44,0⟩,
  ⟨44,44,45,44⟩,
  ⟨45,45,45,45⟩,
  ⟨45,46,46,46⟩,
  ⟨46,46,47,46⟩,
  ⟨47,47,47,47⟩,
  ⟨47,48,48,48⟩,
  ⟨48,48,49,48⟩,
  ⟨49,49,49,49⟩,
  ⟨49,50,50,50⟩,
  ⟨50,50,51,50⟩,
  ⟨51,51,51,51⟩,
  ⟨51,52,52,52⟩,
  ⟨52,52,53,52⟩,
  ⟨53,53,53,53⟩,
  ⟨53,54,54,54⟩,
  ⟨54,54,55,54⟩,
  ⟨55,55,55,55⟩,
  ⟨55,56,56,56⟩,
  ⟨56,56,57,56⟩,
  ⟨57,57,57,57⟩,
  ⟨57,58,58,58⟩,
  ⟨58,58,59,58⟩,
  ⟨59,59,59,59⟩,
  ⟨59,60,60,60⟩,
  ⟨60,60,61,60⟩,
  ⟨61,61,61,61⟩,
  ⟨61,62,62,62⟩,
  ⟨62,62,63,62⟩,
  ⟨63,63,63,63⟩,
  ⟨63,64,64,64⟩,
  ⟨64,64,65,64⟩,
  ⟨65,65,65,65⟩,
  ⟨65,66,66,66⟩,
  ⟨66,66,67,66⟩,
  ⟨67,67,67,67⟩,
  ⟨67,68,68,68⟩,
  ⟨68,68,69,68⟩,
  ⟨69,69,69,69⟩,
  ⟨69,70,70,70⟩,
  ⟨70,70,71,70⟩,
  ⟨71,71,71,71⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_037_000_042 : correctionsCheck 37 0 witness_037_000_042=true := by decide +kernel
theorem PackedCorrection_037_000_042 (i : Nat) (hi : i < 42) : Exact.linearCorrectionCase (0+i) 37=true :=
  correctionsCheck_sound 37 0 witness_037_000_042 cert_037_000_042 i (by rw [show witness_037_000_042.length=42 by decide]; exact hi)
end ShortSpider.Packed
