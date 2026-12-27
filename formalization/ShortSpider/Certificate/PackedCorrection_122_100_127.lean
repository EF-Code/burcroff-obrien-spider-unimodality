import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_122_100_127 : List Modes := [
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
  ⟨219,220,220,220⟩,
  ⟨220,220,220,220⟩,
  ⟨220,221,221,221⟩,
  ⟨221,222,222,222⟩,
  ⟨222,222,222,222⟩,
  ⟨222,223,223,223⟩,
  ⟨223,224,224,224⟩,
  ⟨224,224,224,224⟩,
  ⟨224,225,225,225⟩,
  ⟨225,226,226,226⟩,
  ⟨226,226,226,226⟩,
  ⟨226,227,227,227⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_122_100_127 : correctionsCheck 122 100 witness_122_100_127=true := by decide +kernel
theorem PackedCorrection_122_100_127 (i : Nat) (hi : i < 27) : Exact.linearCorrectionCase (100+i) 122=true :=
  correctionsCheck_sound 122 100 witness_122_100_127 cert_122_100_127 i (by rw [show witness_122_100_127.length=27 by decide]; exact hi)
end ShortSpider.Packed
