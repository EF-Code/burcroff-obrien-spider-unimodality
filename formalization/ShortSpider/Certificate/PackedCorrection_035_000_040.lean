import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_035_000_040 : List Modes := [
  ⟨41,41,42,0⟩,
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
  ⟨67,67,68,67⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_035_000_040 : correctionsCheck 35 0 witness_035_000_040=true := by decide +kernel
theorem PackedCorrection_035_000_040 (i : Nat) (hi : i < 40) : Exact.linearCorrectionCase (0+i) 35=true :=
  correctionsCheck_sound 35 0 witness_035_000_040 cert_035_000_040 i (by rw [show witness_035_000_040.length=40 by decide]; exact hi)
end ShortSpider.Packed
