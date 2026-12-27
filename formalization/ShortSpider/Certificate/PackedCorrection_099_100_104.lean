import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_099_100_104 : List Modes := [
  ⟨182,183,183,183⟩,
  ⟨183,183,184,183⟩,
  ⟨184,184,184,184⟩,
  ⟨184,185,185,185⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_099_100_104 : correctionsCheck 99 100 witness_099_100_104=true := by decide +kernel
theorem PackedCorrection_099_100_104 (i : Nat) (hi : i < 4) : Exact.linearCorrectionCase (100+i) 99=true :=
  correctionsCheck_sound 99 100 witness_099_100_104 cert_099_100_104 i (by rw [show witness_099_100_104.length=4 by decide]; exact hi)
end ShortSpider.Packed
