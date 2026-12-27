import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_120_100_125 : List Modes := [
  ⟨207,207,207,207⟩,
  ⟨207,208,208,208⟩,
  ⟨208,209,209,209⟩,
  ⟨209,209,209,209⟩,
  ⟨209,210,210,210⟩,
  ⟨210,211,211,211⟩,
  ⟨211,211,211,211⟩,
  ⟨211,212,212,212⟩,
  ⟨212,213,213,213⟩,
  ⟨213,213,213,213⟩,
  ⟨213,214,214,214⟩,
  ⟨214,215,215,215⟩,
  ⟨215,215,215,215⟩,
  ⟨215,216,216,216⟩,
  ⟨216,217,217,217⟩,
  ⟨217,217,217,217⟩,
  ⟨217,218,218,218⟩,
  ⟨218,219,219,219⟩,
  ⟨219,219,219,219⟩,
  ⟨219,220,220,220⟩,
  ⟨220,221,221,221⟩,
  ⟨221,221,221,221⟩,
  ⟨221,222,222,222⟩,
  ⟨222,223,223,223⟩,
  ⟨223,223,223,223⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_120_100_125 : correctionsCheck 120 100 witness_120_100_125=true := by decide +kernel
theorem PackedCorrection_120_100_125 (i : Nat) (hi : i < 25) : Exact.linearCorrectionCase (100+i) 120=true :=
  correctionsCheck_sound 120 100 witness_120_100_125 cert_120_100_125 i (by rw [show witness_120_100_125.length=25 by decide]; exact hi)
end ShortSpider.Packed
