import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_106_100_111 : List Modes := [
  ⟨190,191,191,191⟩,
  ⟨191,192,192,192⟩,
  ⟨192,192,192,192⟩,
  ⟨192,193,193,193⟩,
  ⟨193,194,194,194⟩,
  ⟨194,194,194,194⟩,
  ⟨194,195,195,195⟩,
  ⟨195,196,196,196⟩,
  ⟨196,196,196,196⟩,
  ⟨196,197,197,197⟩,
  ⟨197,198,198,198⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_106_100_111 : correctionsCheck 106 100 witness_106_100_111=true := by decide +kernel
theorem PackedCorrection_106_100_111 (i : Nat) (hi : i < 11) : Exact.linearCorrectionCase (100+i) 106=true :=
  correctionsCheck_sound 106 100 witness_106_100_111 cert_106_100_111 i (by rw [show witness_106_100_111.length=11 by decide]; exact hi)
end ShortSpider.Packed
