import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_127_100_132 : List Modes := [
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
  ⟨228,229,229,229⟩,
  ⟨229,229,230,229⟩,
  ⟨230,230,230,230⟩,
  ⟨230,231,231,231⟩,
  ⟨231,231,232,231⟩,
  ⟨232,232,232,232⟩,
  ⟨232,233,233,233⟩,
  ⟨233,233,234,233⟩,
  ⟨234,234,234,234⟩,
  ⟨234,235,235,235⟩,
  ⟨235,235,236,235⟩,
  ⟨236,236,236,236⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_127_100_132 : correctionsCheck 127 100 witness_127_100_132=true := by decide +kernel
theorem PackedCorrection_127_100_132 (i : Nat) (hi : i < 32) : Exact.linearCorrectionCase (100+i) 127=true :=
  correctionsCheck_sound 127 100 witness_127_100_132 cert_127_100_132 i (by rw [show witness_127_100_132.length=32 by decide]; exact hi)
end ShortSpider.Packed
