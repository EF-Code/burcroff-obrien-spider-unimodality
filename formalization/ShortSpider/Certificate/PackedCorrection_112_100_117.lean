import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_112_100_117 : List Modes := [
  ⟨197,198,198,198⟩,
  ⟨198,199,199,199⟩,
  ⟨199,199,199,199⟩,
  ⟨199,200,200,200⟩,
  ⟨200,201,201,201⟩,
  ⟨201,201,201,201⟩,
  ⟨201,202,202,202⟩,
  ⟨202,203,203,203⟩,
  ⟨203,203,203,203⟩,
  ⟨203,204,204,204⟩,
  ⟨204,205,205,205⟩,
  ⟨205,205,205,205⟩,
  ⟨205,206,206,206⟩,
  ⟨206,207,207,207⟩,
  ⟨207,207,207,207⟩,
  ⟨207,208,208,208⟩,
  ⟨208,209,209,209⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_112_100_117 : correctionsCheck 112 100 witness_112_100_117=true := by decide +kernel
theorem PackedCorrection_112_100_117 (i : Nat) (hi : i < 17) : Exact.linearCorrectionCase (100+i) 112=true :=
  correctionsCheck_sound 112 100 witness_112_100_117 cert_112_100_117 i (by rw [show witness_112_100_117.length=17 by decide]; exact hi)
end ShortSpider.Packed
