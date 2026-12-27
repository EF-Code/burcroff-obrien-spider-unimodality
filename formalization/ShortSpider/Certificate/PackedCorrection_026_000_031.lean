import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_026_000_031 : List Modes := [
  ⟨30,31,31,0⟩,
  ⟨31,32,32,32⟩,
  ⟨32,32,32,32⟩,
  ⟨32,33,33,33⟩,
  ⟨33,34,34,34⟩,
  ⟨34,34,34,34⟩,
  ⟨34,35,35,35⟩,
  ⟨35,36,36,36⟩,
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
  ⟨50,51,51,51⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_026_000_031 : correctionsCheck 26 0 witness_026_000_031=true := by decide +kernel
theorem PackedCorrection_026_000_031 (i : Nat) (hi : i < 31) : Exact.linearCorrectionCase (0+i) 26=true :=
  correctionsCheck_sound 26 0 witness_026_000_031 cert_026_000_031 i (by rw [show witness_026_000_031.length=31 by decide]; exact hi)
end ShortSpider.Packed
