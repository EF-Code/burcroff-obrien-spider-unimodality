import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_126_100_131 : List Modes := [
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
  ⟨226,227,227,227⟩,
  ⟨227,228,228,228⟩,
  ⟨228,228,228,228⟩,
  ⟨228,229,229,229⟩,
  ⟨229,230,230,230⟩,
  ⟨230,230,230,230⟩,
  ⟨230,231,231,231⟩,
  ⟨231,232,232,232⟩,
  ⟨232,232,232,232⟩,
  ⟨232,233,233,233⟩,
  ⟨233,234,234,234⟩,
  ⟨234,234,234,234⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_126_100_131 : correctionsCheck 126 100 witness_126_100_131=true := by decide +kernel
theorem PackedCorrection_126_100_131 (i : Nat) (hi : i < 31) : Exact.linearCorrectionCase (100+i) 126=true :=
  correctionsCheck_sound 126 100 witness_126_100_131 cert_126_100_131 i (by rw [show witness_126_100_131.length=31 by decide]; exact hi)
end ShortSpider.Packed
