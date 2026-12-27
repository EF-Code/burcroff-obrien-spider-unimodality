import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_115_100_120 : List Modes := [
  ⟨201,201,202,201⟩,
  ⟨202,202,202,202⟩,
  ⟨202,203,203,203⟩,
  ⟨203,203,204,203⟩,
  ⟨204,204,204,204⟩,
  ⟨204,205,205,205⟩,
  ⟨205,205,206,205⟩,
  ⟨206,206,206,206⟩,
  ⟨206,207,207,207⟩,
  ⟨207,207,208,207⟩,
  ⟨208,208,208,208⟩,
  ⟨208,209,209,209⟩,
  ⟨209,209,210,209⟩,
  ⟨210,210,210,210⟩,
  ⟨210,211,211,211⟩,
  ⟨211,211,212,211⟩,
  ⟨212,212,212,212⟩,
  ⟨212,213,213,213⟩,
  ⟨213,213,214,213⟩,
  ⟨214,214,214,214⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_115_100_120 : correctionsCheck 115 100 witness_115_100_120=true := by decide +kernel
theorem PackedCorrection_115_100_120 (i : Nat) (hi : i < 20) : Exact.linearCorrectionCase (100+i) 115=true :=
  correctionsCheck_sound 115 100 witness_115_100_120 cert_115_100_120 i (by rw [show witness_115_100_120.length=20 by decide]; exact hi)
end ShortSpider.Packed
