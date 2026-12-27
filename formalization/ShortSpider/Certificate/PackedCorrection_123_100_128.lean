import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_123_100_128 : List Modes := [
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
  ⟨221,221,222,221⟩,
  ⟨222,222,222,222⟩,
  ⟨222,223,223,223⟩,
  ⟨223,223,224,223⟩,
  ⟨224,224,224,224⟩,
  ⟨224,225,225,225⟩,
  ⟨225,225,226,225⟩,
  ⟨226,226,226,226⟩,
  ⟨226,227,227,227⟩,
  ⟨227,227,228,227⟩,
  ⟨228,228,228,228⟩,
  ⟨228,229,229,229⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_123_100_128 : correctionsCheck 123 100 witness_123_100_128=true := by decide +kernel
theorem PackedCorrection_123_100_128 (i : Nat) (hi : i < 28) : Exact.linearCorrectionCase (100+i) 123=true :=
  correctionsCheck_sound 123 100 witness_123_100_128 cert_123_100_128 i (by rw [show witness_123_100_128.length=28 by decide]; exact hi)
end ShortSpider.Packed
