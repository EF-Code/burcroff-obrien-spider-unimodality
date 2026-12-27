import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_008_000_013 : List Modes := [
  ⟨9,10,10,0⟩,
  ⟨10,10,11,10⟩,
  ⟨11,11,11,11⟩,
  ⟨11,12,12,12⟩,
  ⟨12,12,13,12⟩,
  ⟨13,13,13,13⟩,
  ⟨13,14,14,14⟩,
  ⟨14,14,15,14⟩,
  ⟨15,15,15,15⟩,
  ⟨15,16,16,16⟩,
  ⟨16,16,17,17⟩,
  ⟨17,17,17,17⟩,
  ⟨17,18,18,18⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_008_000_013 : correctionsCheck 8 0 witness_008_000_013=true := by decide +kernel
theorem PackedCorrection_008_000_013 (i : Nat) (hi : i < 13) : Exact.linearCorrectionCase (0+i) 8=true :=
  correctionsCheck_sound 8 0 witness_008_000_013 cert_008_000_013 i (by simpa using hi)
end ShortSpider.Packed
