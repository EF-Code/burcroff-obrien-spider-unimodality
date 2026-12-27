import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_121_100_126 : List Modes := [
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
  ⟨217,218,218,218⟩,
  ⟨218,218,219,218⟩,
  ⟨219,219,219,219⟩,
  ⟨219,220,220,220⟩,
  ⟨220,220,221,220⟩,
  ⟨221,221,221,221⟩,
  ⟨221,222,222,222⟩,
  ⟨222,222,223,222⟩,
  ⟨223,223,223,223⟩,
  ⟨223,224,224,224⟩,
  ⟨224,224,225,224⟩,
  ⟨225,225,225,225⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_121_100_126 : correctionsCheck 121 100 witness_121_100_126=true := by decide +kernel
theorem PackedCorrection_121_100_126 (i : Nat) (hi : i < 26) : Exact.linearCorrectionCase (100+i) 121=true :=
  correctionsCheck_sound 121 100 witness_121_100_126 cert_121_100_126 i (by rw [show witness_121_100_126.length=26 by decide]; exact hi)
end ShortSpider.Packed
