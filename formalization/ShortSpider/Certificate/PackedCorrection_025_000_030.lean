import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_025_000_030 : List Modes := [
  ⟨29,30,30,0⟩,
  ⟨30,30,31,30⟩,
  ⟨31,31,31,31⟩,
  ⟨31,32,32,32⟩,
  ⟨32,32,33,32⟩,
  ⟨33,33,33,33⟩,
  ⟨33,34,34,34⟩,
  ⟨34,34,35,34⟩,
  ⟨35,35,35,35⟩,
  ⟨35,36,36,36⟩,
  ⟨36,36,37,36⟩,
  ⟨37,37,37,37⟩,
  ⟨37,38,38,38⟩,
  ⟨38,38,39,38⟩,
  ⟨39,39,39,39⟩,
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
  ⟨49,49,49,49⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_025_000_030 : correctionsCheck 25 0 witness_025_000_030=true := by decide +kernel
theorem PackedCorrection_025_000_030 (i : Nat) (hi : i < 30) : Exact.linearCorrectionCase (0+i) 25=true :=
  correctionsCheck_sound 25 0 witness_025_000_030 cert_025_000_030 i (by rw [show witness_025_000_030.length=30 by decide]; exact hi)
end ShortSpider.Packed
