import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_125_100_130 : List Modes := [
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
  ⟨225,225,225,225⟩,
  ⟨225,226,226,226⟩,
  ⟨226,226,227,226⟩,
  ⟨227,227,227,227⟩,
  ⟨227,228,228,228⟩,
  ⟨228,228,229,228⟩,
  ⟨229,229,229,229⟩,
  ⟨229,230,230,230⟩,
  ⟨230,230,231,230⟩,
  ⟨231,231,231,231⟩,
  ⟨231,232,232,232⟩,
  ⟨232,232,233,232⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_125_100_130 : correctionsCheck 125 100 witness_125_100_130=true := by decide +kernel
theorem PackedCorrection_125_100_130 (i : Nat) (hi : i < 30) : Exact.linearCorrectionCase (100+i) 125=true :=
  correctionsCheck_sound 125 100 witness_125_100_130 cert_125_100_130 i (by rw [show witness_125_100_130.length=30 by decide]; exact hi)
end ShortSpider.Packed
