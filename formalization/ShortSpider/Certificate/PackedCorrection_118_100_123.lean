import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_118_100_123 : List Modes := [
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
  ⟨212,212,212,212⟩,
  ⟨212,213,213,213⟩,
  ⟨213,214,214,214⟩,
  ⟨214,214,214,214⟩,
  ⟨214,215,215,215⟩,
  ⟨215,216,216,216⟩,
  ⟨216,216,216,216⟩,
  ⟨216,217,217,217⟩,
  ⟨217,218,218,218⟩,
  ⟨218,218,218,218⟩,
  ⟨218,219,219,219⟩,
  ⟨219,220,220,220⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_118_100_123 : correctionsCheck 118 100 witness_118_100_123=true := by decide +kernel
theorem PackedCorrection_118_100_123 (i : Nat) (hi : i < 23) : Exact.linearCorrectionCase (100+i) 118=true :=
  correctionsCheck_sound 118 100 witness_118_100_123 cert_118_100_123 i (by rw [show witness_118_100_123.length=23 by decide]; exact hi)
end ShortSpider.Packed
