import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_007_000_012 : List Modes := [
  ⟨8,9,9,0⟩,
  ⟨9,9,10,9⟩,
  ⟨10,10,10,10⟩,
  ⟨10,11,11,11⟩,
  ⟨11,11,12,11⟩,
  ⟨12,12,12,12⟩,
  ⟨12,13,13,13⟩,
  ⟨13,13,14,13⟩,
  ⟨14,14,14,14⟩,
  ⟨14,15,15,15⟩,
  ⟨15,15,16,15⟩,
  ⟨16,16,16,16⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_007_000_012 : correctionsCheck 7 0 witness_007_000_012=true := by decide +kernel
theorem PackedCorrection_007_000_012 (i : Nat) (hi : i < 12) : Exact.linearCorrectionCase (0+i) 7=true :=
  correctionsCheck_sound 7 0 witness_007_000_012 cert_007_000_012 i (by simpa using hi)
end ShortSpider.Packed
