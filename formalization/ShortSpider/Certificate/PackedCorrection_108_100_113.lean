import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_108_100_113 : List Modes := [
  ⟨193,193,193,193⟩,
  ⟨193,194,194,194⟩,
  ⟨194,195,195,195⟩,
  ⟨195,195,195,195⟩,
  ⟨195,196,196,196⟩,
  ⟨196,197,197,197⟩,
  ⟨197,197,197,197⟩,
  ⟨197,198,198,198⟩,
  ⟨198,199,199,199⟩,
  ⟨199,199,199,199⟩,
  ⟨199,200,200,200⟩,
  ⟨200,201,201,201⟩,
  ⟨201,201,201,201⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_108_100_113 : correctionsCheck 108 100 witness_108_100_113=true := by decide +kernel
theorem PackedCorrection_108_100_113 (i : Nat) (hi : i < 13) : Exact.linearCorrectionCase (100+i) 108=true :=
  correctionsCheck_sound 108 100 witness_108_100_113 cert_108_100_113 i (by rw [show witness_108_100_113.length=13 by decide]; exact hi)
end ShortSpider.Packed
