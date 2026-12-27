import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_032_000_037 : List Modes := [
  ⟨37,38,38,0⟩,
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
  ⟨54,55,55,55⟩,
  ⟨55,55,55,55⟩,
  ⟨55,56,56,56⟩,
  ⟨56,57,57,57⟩,
  ⟨57,57,57,57⟩,
  ⟨57,58,58,58⟩,
  ⟨58,59,59,59⟩,
  ⟨59,59,59,59⟩,
  ⟨59,60,60,60⟩,
  ⟨60,61,61,61⟩,
  ⟨61,61,61,61⟩,
  ⟨61,62,62,62⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_032_000_037 : correctionsCheck 32 0 witness_032_000_037=true := by decide +kernel
theorem PackedCorrection_032_000_037 (i : Nat) (hi : i < 37) : Exact.linearCorrectionCase (0+i) 32=true :=
  correctionsCheck_sound 32 0 witness_032_000_037 cert_032_000_037 i (by rw [show witness_032_000_037.length=37 by decide]; exact hi)
end ShortSpider.Packed
