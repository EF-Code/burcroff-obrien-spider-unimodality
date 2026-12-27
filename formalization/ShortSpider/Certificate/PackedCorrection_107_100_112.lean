import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_107_100_112 : List Modes := [
  ⟨192,192,192,192⟩,
  ⟨192,193,193,193⟩,
  ⟨193,193,194,193⟩,
  ⟨194,194,194,194⟩,
  ⟨194,195,195,195⟩,
  ⟨195,195,196,195⟩,
  ⟨196,196,196,196⟩,
  ⟨196,197,197,197⟩,
  ⟨197,197,198,197⟩,
  ⟨198,198,198,198⟩,
  ⟨198,199,199,199⟩,
  ⟨199,199,200,199⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_107_100_112 : correctionsCheck 107 100 witness_107_100_112=true := by decide +kernel
theorem PackedCorrection_107_100_112 (i : Nat) (hi : i < 12) : Exact.linearCorrectionCase (100+i) 107=true :=
  correctionsCheck_sound 107 100 witness_107_100_112 cert_107_100_112 i (by rw [show witness_107_100_112.length=12 by decide]; exact hi)
end ShortSpider.Packed
