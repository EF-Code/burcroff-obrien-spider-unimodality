import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_180_000_020 : List Modes := [
  ⟨210,211,211,0⟩,
  ⟨211,211,211,211⟩,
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
  ⟨223,223,223,223⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_180_000_020 : correctionsCheck 180 0 witness_180_000_020=true := by decide +kernel
theorem PackedCorrection_180_000_020 (i : Nat) (hi : i < 20) : Exact.linearCorrectionCase (0+i) 180=true :=
  correctionsCheck_sound 180 0 witness_180_000_020 cert_180_000_020 i (by simpa using hi)
end ShortSpider.Packed
