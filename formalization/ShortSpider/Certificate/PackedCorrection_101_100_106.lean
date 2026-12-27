import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_101_100_106 : List Modes := [
  ⟨185,185,185,185⟩,
  ⟨185,186,186,186⟩,
  ⟨186,186,187,186⟩,
  ⟨187,187,187,187⟩,
  ⟨187,188,188,188⟩,
  ⟨188,188,189,188⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_101_100_106 : correctionsCheck 101 100 witness_101_100_106=true := by decide +kernel
theorem PackedCorrection_101_100_106 (i : Nat) (hi : i < 6) : Exact.linearCorrectionCase (100+i) 101=true :=
  correctionsCheck_sound 101 100 witness_101_100_106 cert_101_100_106 i (by rw [show witness_101_100_106.length=6 by decide]; exact hi)
end ShortSpider.Packed
