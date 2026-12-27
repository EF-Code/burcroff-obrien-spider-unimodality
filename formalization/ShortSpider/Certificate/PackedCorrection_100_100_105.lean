import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_100_100_105 : List Modes := [
  ⟨183,184,184,184⟩,
  ⟨184,185,185,185⟩,
  ⟨185,185,185,185⟩,
  ⟨185,186,186,186⟩,
  ⟨186,187,187,187⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_100_100_105 : correctionsCheck 100 100 witness_100_100_105=true := by decide +kernel
theorem PackedCorrection_100_100_105 (i : Nat) (hi : i < 5) : Exact.linearCorrectionCase (100+i) 100=true :=
  correctionsCheck_sound 100 100 witness_100_100_105 cert_100_100_105 i (by rw [show witness_100_100_105.length=5 by decide]; exact hi)
end ShortSpider.Packed
