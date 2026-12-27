import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_033_000_038 : List Modes := [
  ⟨39,39,39,0⟩,
  ⟨39,40,40,40⟩,
  ⟨40,40,41,40⟩,
  ⟨41,41,41,41⟩,
  ⟨41,42,42,42⟩,
  ⟨42,42,43,42⟩,
  ⟨43,43,43,43⟩,
  ⟨43,44,44,44⟩,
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
  ⟨63,64,64,64⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_033_000_038 : correctionsCheck 33 0 witness_033_000_038=true := by decide +kernel
theorem PackedCorrection_033_000_038 (i : Nat) (hi : i < 38) : Exact.linearCorrectionCase (0+i) 33=true :=
  correctionsCheck_sound 33 0 witness_033_000_038 cert_033_000_038 i (by rw [show witness_033_000_038.length=38 by decide]; exact hi)
end ShortSpider.Packed
