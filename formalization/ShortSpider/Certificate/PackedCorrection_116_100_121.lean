import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_116_100_121 : List Modes := [
  ⟨202,203,203,203⟩,
  ⟨203,203,203,203⟩,
  ⟨203,204,204,204⟩,
  ⟨204,205,205,205⟩,
  ⟨205,205,205,205⟩,
  ⟨205,206,206,206⟩,
  ⟨206,207,207,207⟩,
  ⟨207,207,207,207⟩,
  ⟨207,208,208,208⟩,
  ⟨208,209,209,209⟩,
  ⟨209,209,209,209⟩,
  ⟨209,210,210,210⟩,
  ⟨210,211,211,211⟩,
  ⟨211,211,211,211⟩,
  ⟨211,212,212,212⟩,
  ⟨212,213,213,213⟩,
  ⟨213,213,213,213⟩,
  ⟨213,214,214,214⟩,
  ⟨214,215,215,215⟩,
  ⟨215,215,215,215⟩,
  ⟨215,216,216,216⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_116_100_121 : correctionsCheck 116 100 witness_116_100_121=true := by decide +kernel
theorem PackedCorrection_116_100_121 (i : Nat) (hi : i < 21) : Exact.linearCorrectionCase (100+i) 116=true :=
  correctionsCheck_sound 116 100 witness_116_100_121 cert_116_100_121 i (by rw [show witness_116_100_121.length=21 by decide]; exact hi)
end ShortSpider.Packed
