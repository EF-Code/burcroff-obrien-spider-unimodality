import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_119_100_124 : List Modes := [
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
  ⟨214,214,214,214⟩,
  ⟨214,215,215,215⟩,
  ⟨215,215,216,215⟩,
  ⟨216,216,216,216⟩,
  ⟨216,217,217,217⟩,
  ⟨217,217,218,217⟩,
  ⟨218,218,218,218⟩,
  ⟨218,219,219,219⟩,
  ⟨219,219,220,219⟩,
  ⟨220,220,220,220⟩,
  ⟨220,221,221,221⟩,
  ⟨221,221,222,221⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_119_100_124 : correctionsCheck 119 100 witness_119_100_124=true := by decide +kernel
theorem PackedCorrection_119_100_124 (i : Nat) (hi : i < 24) : Exact.linearCorrectionCase (100+i) 119=true :=
  correctionsCheck_sound 119 100 witness_119_100_124 cert_119_100_124 i (by rw [show witness_119_100_124.length=24 by decide]; exact hi)
end ShortSpider.Packed
