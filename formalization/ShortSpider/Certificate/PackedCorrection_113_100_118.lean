import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_113_100_118 : List Modes := [
  ⟨199,199,199,199⟩,
  ⟨199,200,200,200⟩,
  ⟨200,200,201,200⟩,
  ⟨201,201,201,201⟩,
  ⟨201,202,202,202⟩,
  ⟨202,202,203,202⟩,
  ⟨203,203,203,203⟩,
  ⟨203,204,204,204⟩,
  ⟨204,204,205,204⟩,
  ⟨205,205,205,205⟩,
  ⟨205,206,206,206⟩,
  ⟨206,206,207,206⟩,
  ⟨207,207,207,207⟩,
  ⟨207,208,208,208⟩,
  ⟨208,208,209,208⟩,
  ⟨209,209,209,209⟩,
  ⟨209,210,210,210⟩,
  ⟨210,210,211,210⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_113_100_118 : correctionsCheck 113 100 witness_113_100_118=true := by decide +kernel
theorem PackedCorrection_113_100_118 (i : Nat) (hi : i < 18) : Exact.linearCorrectionCase (100+i) 113=true :=
  correctionsCheck_sound 113 100 witness_113_100_118 cert_113_100_118 i (by rw [show witness_113_100_118.length=18 by decide]; exact hi)
end ShortSpider.Packed
