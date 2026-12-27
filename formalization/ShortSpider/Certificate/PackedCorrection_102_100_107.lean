import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_102_100_107 : List Modes := [
  ⟨186,186,186,186⟩,
  ⟨186,187,187,187⟩,
  ⟨187,188,188,188⟩,
  ⟨188,188,188,188⟩,
  ⟨188,189,189,189⟩,
  ⟨189,190,190,190⟩,
  ⟨190,190,190,190⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_102_100_107 : correctionsCheck 102 100 witness_102_100_107=true := by decide +kernel
theorem PackedCorrection_102_100_107 (i : Nat) (hi : i < 7) : Exact.linearCorrectionCase (100+i) 102=true :=
  correctionsCheck_sound 102 100 witness_102_100_107 cert_102_100_107 i (by rw [show witness_102_100_107.length=7 by decide]; exact hi)
end ShortSpider.Packed
