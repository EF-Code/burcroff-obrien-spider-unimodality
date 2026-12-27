import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_010_000_015 : List Modes := [
  ⟨12,12,12,0⟩,
  ⟨12,13,13,13⟩,
  ⟨13,13,14,13⟩,
  ⟨14,14,14,14⟩,
  ⟨14,15,15,15⟩,
  ⟨15,15,16,15⟩,
  ⟨16,16,16,16⟩,
  ⟨16,17,17,17⟩,
  ⟨17,17,18,17⟩,
  ⟨18,18,18,18⟩,
  ⟨18,19,19,19⟩,
  ⟨19,20,20,19⟩,
  ⟨20,20,20,20⟩,
  ⟨20,21,21,21⟩,
  ⟨21,22,22,21⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_010_000_015 : correctionsCheck 10 0 witness_010_000_015=true := by decide +kernel
theorem PackedCorrection_010_000_015 (i : Nat) (hi : i < 15) : Exact.linearCorrectionCase (0+i) 10=true :=
  correctionsCheck_sound 10 0 witness_010_000_015 cert_010_000_015 i (by simpa using hi)
end ShortSpider.Packed
