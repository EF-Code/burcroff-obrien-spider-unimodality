import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_109_100_114 : List Modes := [
  ⟨194,194,195,194⟩,
  ⟨195,195,195,195⟩,
  ⟨195,196,196,196⟩,
  ⟨196,196,197,196⟩,
  ⟨197,197,197,197⟩,
  ⟨197,198,198,198⟩,
  ⟨198,198,199,198⟩,
  ⟨199,199,199,199⟩,
  ⟨199,200,200,200⟩,
  ⟨200,200,201,200⟩,
  ⟨201,201,201,201⟩,
  ⟨201,202,202,202⟩,
  ⟨202,202,203,202⟩,
  ⟨203,203,203,203⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_109_100_114 : correctionsCheck 109 100 witness_109_100_114=true := by decide +kernel
theorem PackedCorrection_109_100_114 (i : Nat) (hi : i < 14) : Exact.linearCorrectionCase (100+i) 109=true :=
  correctionsCheck_sound 109 100 witness_109_100_114 cert_109_100_114 i (by rw [show witness_109_100_114.length=14 by decide]; exact hi)
end ShortSpider.Packed
