import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_103_100_108 : List Modes := [
  ⟨187,187,188,187⟩,
  ⟨188,188,188,188⟩,
  ⟨188,189,189,189⟩,
  ⟨189,189,190,189⟩,
  ⟨190,190,190,190⟩,
  ⟨190,191,191,191⟩,
  ⟨191,191,192,191⟩,
  ⟨192,192,192,192⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_103_100_108 : correctionsCheck 103 100 witness_103_100_108=true := by decide +kernel
theorem PackedCorrection_103_100_108 (i : Nat) (hi : i < 8) : Exact.linearCorrectionCase (100+i) 103=true :=
  correctionsCheck_sound 103 100 witness_103_100_108 cert_103_100_108 i (by rw [show witness_103_100_108.length=8 by decide]; exact hi)
end ShortSpider.Packed
