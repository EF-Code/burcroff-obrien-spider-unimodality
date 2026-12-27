import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_124_100_129 : List Modes := [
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
  ⟨223,223,223,223⟩,
  ⟨223,224,224,224⟩,
  ⟨224,225,225,225⟩,
  ⟨225,225,225,225⟩,
  ⟨225,226,226,226⟩,
  ⟨226,227,227,227⟩,
  ⟨227,227,227,227⟩,
  ⟨227,228,228,228⟩,
  ⟨228,229,229,229⟩,
  ⟨229,229,229,229⟩,
  ⟨229,230,230,230⟩,
  ⟨230,231,231,231⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_124_100_129 : correctionsCheck 124 100 witness_124_100_129=true := by decide +kernel
theorem PackedCorrection_124_100_129 (i : Nat) (hi : i < 29) : Exact.linearCorrectionCase (100+i) 124=true :=
  correctionsCheck_sound 124 100 witness_124_100_129 cert_124_100_129 i (by rw [show witness_124_100_129.length=29 by decide]; exact hi)
end ShortSpider.Packed
