import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_105_100_110 : List Modes := [
  ⟨189,190,190,190⟩,
  ⟨190,190,191,190⟩,
  ⟨191,191,191,191⟩,
  ⟨191,192,192,192⟩,
  ⟨192,192,193,192⟩,
  ⟨193,193,193,193⟩,
  ⟨193,194,194,194⟩,
  ⟨194,194,195,194⟩,
  ⟨195,195,195,195⟩,
  ⟨195,196,196,196⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_105_100_110 : correctionsCheck 105 100 witness_105_100_110=true := by decide +kernel
theorem PackedCorrection_105_100_110 (i : Nat) (hi : i < 10) : Exact.linearCorrectionCase (100+i) 105=true :=
  correctionsCheck_sound 105 100 witness_105_100_110 cert_105_100_110 i (by rw [show witness_105_100_110.length=10 by decide]; exact hi)
end ShortSpider.Packed
