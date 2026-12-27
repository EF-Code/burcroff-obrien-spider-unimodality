import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_111_100_116 : List Modes := [
  ⟨196,197,197,197⟩,
  ⟨197,197,198,197⟩,
  ⟨198,198,198,198⟩,
  ⟨198,199,199,199⟩,
  ⟨199,199,200,199⟩,
  ⟨200,200,200,200⟩,
  ⟨200,201,201,201⟩,
  ⟨201,201,202,201⟩,
  ⟨202,202,202,202⟩,
  ⟨202,203,203,203⟩,
  ⟨203,203,204,203⟩,
  ⟨204,204,204,204⟩,
  ⟨204,205,205,205⟩,
  ⟨205,205,206,205⟩,
  ⟨206,206,206,206⟩,
  ⟨206,207,207,207⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_111_100_116 : correctionsCheck 111 100 witness_111_100_116=true := by decide +kernel
theorem PackedCorrection_111_100_116 (i : Nat) (hi : i < 16) : Exact.linearCorrectionCase (100+i) 111=true :=
  correctionsCheck_sound 111 100 witness_111_100_116 cert_111_100_116 i (by rw [show witness_111_100_116.length=16 by decide]; exact hi)
end ShortSpider.Packed
