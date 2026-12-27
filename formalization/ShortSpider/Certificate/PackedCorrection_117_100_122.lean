import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_117_100_122 : List Modes := [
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
  ⟨210,210,211,210⟩,
  ⟨211,211,211,211⟩,
  ⟨211,212,212,212⟩,
  ⟨212,212,213,212⟩,
  ⟨213,213,213,213⟩,
  ⟨213,214,214,214⟩,
  ⟨214,214,215,214⟩,
  ⟨215,215,215,215⟩,
  ⟨215,216,216,216⟩,
  ⟨216,216,217,216⟩,
  ⟨217,217,217,217⟩,
  ⟨217,218,218,218⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_117_100_122 : correctionsCheck 117 100 witness_117_100_122=true := by decide +kernel
theorem PackedCorrection_117_100_122 (i : Nat) (hi : i < 22) : Exact.linearCorrectionCase (100+i) 117=true :=
  correctionsCheck_sound 117 100 witness_117_100_122 cert_117_100_122 i (by rw [show witness_117_100_122.length=22 by decide]; exact hi)
end ShortSpider.Packed
