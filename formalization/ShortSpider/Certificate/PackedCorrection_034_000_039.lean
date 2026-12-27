import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_034_000_039 : List Modes := [
  ⟨40,40,40,0⟩,
  ⟨40,41,41,41⟩,
  ⟨41,42,42,42⟩,
  ⟨42,42,42,42⟩,
  ⟨42,43,43,43⟩,
  ⟨43,44,44,44⟩,
  ⟨44,44,44,44⟩,
  ⟨44,45,45,45⟩,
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
  ⟨65,66,66,66⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_034_000_039 : correctionsCheck 34 0 witness_034_000_039=true := by decide +kernel
theorem PackedCorrection_034_000_039 (i : Nat) (hi : i < 39) : Exact.linearCorrectionCase (0+i) 34=true :=
  correctionsCheck_sound 34 0 witness_034_000_039 cert_034_000_039 i (by rw [show witness_034_000_039.length=39 by decide]; exact hi)
end ShortSpider.Packed
