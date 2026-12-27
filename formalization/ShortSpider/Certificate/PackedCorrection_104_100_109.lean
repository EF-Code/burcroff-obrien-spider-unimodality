import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_104_100_109 : List Modes := [
  ⟨188,189,189,189⟩,
  ⟨189,189,189,189⟩,
  ⟨189,190,190,190⟩,
  ⟨190,191,191,191⟩,
  ⟨191,191,191,191⟩,
  ⟨191,192,192,192⟩,
  ⟨192,193,193,193⟩,
  ⟨193,193,193,193⟩,
  ⟨193,194,194,194⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_104_100_109 : correctionsCheck 104 100 witness_104_100_109=true := by decide +kernel
theorem PackedCorrection_104_100_109 (i : Nat) (hi : i < 9) : Exact.linearCorrectionCase (100+i) 104=true :=
  correctionsCheck_sound 104 100 witness_104_100_109 cert_104_100_109 i (by rw [show witness_104_100_109.length=9 by decide]; exact hi)
end ShortSpider.Packed
