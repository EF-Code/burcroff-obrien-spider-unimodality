import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_015_000_020 : List Modes := [
  ⟨17,18,18,0⟩,
  ⟨18,19,19,19⟩,
  ⟨19,19,19,19⟩,
  ⟨19,20,20,20⟩,
  ⟨20,21,21,21⟩,
  ⟨21,21,21,21⟩,
  ⟨21,22,22,22⟩,
  ⟨22,23,23,23⟩,
  ⟨23,23,23,23⟩,
  ⟨23,24,24,24⟩,
  ⟨24,25,25,25⟩,
  ⟨25,25,26,25⟩,
  ⟨26,26,26,26⟩,
  ⟨26,27,27,27⟩,
  ⟨27,27,28,27⟩,
  ⟨28,28,28,28⟩,
  ⟨28,29,29,29⟩,
  ⟨29,29,30,29⟩,
  ⟨30,30,30,30⟩,
  ⟨30,31,31,31⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_015_000_020 : correctionsCheck 15 0 witness_015_000_020=true := by decide +kernel
theorem PackedCorrection_015_000_020 (i : Nat) (hi : i < 20) : Exact.linearCorrectionCase (0+i) 15=true :=
  correctionsCheck_sound 15 0 witness_015_000_020 cert_015_000_020 i (by simpa using hi)
end ShortSpider.Packed
