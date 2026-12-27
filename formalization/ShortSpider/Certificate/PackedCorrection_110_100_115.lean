import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_110_100_115 : List Modes := [
  ⟨195,196,196,196⟩,
  ⟨196,196,196,196⟩,
  ⟨196,197,197,197⟩,
  ⟨197,198,198,198⟩,
  ⟨198,198,198,198⟩,
  ⟨198,199,199,199⟩,
  ⟨199,200,200,200⟩,
  ⟨200,200,200,200⟩,
  ⟨200,201,201,201⟩,
  ⟨201,202,202,202⟩,
  ⟨202,202,202,202⟩,
  ⟨202,203,203,203⟩,
  ⟨203,204,204,204⟩,
  ⟨204,204,204,204⟩,
  ⟨204,205,205,205⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_110_100_115 : correctionsCheck 110 100 witness_110_100_115=true := by decide +kernel
theorem PackedCorrection_110_100_115 (i : Nat) (hi : i < 15) : Exact.linearCorrectionCase (100+i) 110=true :=
  correctionsCheck_sound 110 100 witness_110_100_115 cert_110_100_115 i (by rw [show witness_110_100_115.length=15 by decide]; exact hi)
end ShortSpider.Packed
