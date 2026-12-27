import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_030_000_035 : List Modes := [
  ⟨35,36,36,0⟩,
  ⟨36,36,36,36⟩,
  ⟨36,37,37,37⟩,
  ⟨37,38,38,38⟩,
  ⟨38,38,38,38⟩,
  ⟨38,39,39,39⟩,
  ⟨39,40,40,40⟩,
  ⟨40,40,40,40⟩,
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
  ⟨58,58,58,58⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_030_000_035 : correctionsCheck 30 0 witness_030_000_035=true := by decide +kernel
theorem PackedCorrection_030_000_035 (i : Nat) (hi : i < 35) : Exact.linearCorrectionCase (0+i) 30=true :=
  correctionsCheck_sound 30 0 witness_030_000_035 cert_030_000_035 i (by rw [show witness_030_000_035.length=35 by decide]; exact hi)
end ShortSpider.Packed
