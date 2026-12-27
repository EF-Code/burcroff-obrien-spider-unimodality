import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_114_100_119 : List Modes := [
  ⟨200,200,200,200⟩,
  ⟨200,201,201,201⟩,
  ⟨201,202,202,202⟩,
  ⟨202,202,202,202⟩,
  ⟨202,203,203,203⟩,
  ⟨203,204,204,204⟩,
  ⟨204,204,204,204⟩,
  ⟨204,205,205,205⟩,
  ⟨205,206,206,206⟩,
  ⟨206,206,206,206⟩,
  ⟨206,207,207,207⟩,
  ⟨207,208,208,208⟩,
  ⟨208,208,208,208⟩,
  ⟨208,209,209,209⟩,
  ⟨209,210,210,210⟩,
  ⟨210,210,210,210⟩,
  ⟨210,211,211,211⟩,
  ⟨211,212,212,212⟩,
  ⟨212,212,212,212⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_114_100_119 : correctionsCheck 114 100 witness_114_100_119=true := by decide +kernel
theorem PackedCorrection_114_100_119 (i : Nat) (hi : i < 19) : Exact.linearCorrectionCase (100+i) 114=true :=
  correctionsCheck_sound 114 100 witness_114_100_119 cert_114_100_119 i (by rw [show witness_114_100_119.length=19 by decide]; exact hi)
end ShortSpider.Packed
