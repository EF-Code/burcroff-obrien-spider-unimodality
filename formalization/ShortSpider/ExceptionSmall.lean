import ShortSpider.SmallModeStep

namespace ShortSpider
open Exact

def exceptionSmallChunk (a start count : ℕ) : Bool :=
  (List.range count).all fun j => correctedPairFast
    (spiderCoeffs a (start+j) 0) (spiderCoeffs (a-1) (start+j+1) 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_3_0 : exceptionSmallChunk 3 0 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_3_10 : exceptionSmallChunk 3 10 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_3_20 : exceptionSmallChunk 3 20 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_4_0 : exceptionSmallChunk 4 0 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_4_10 : exceptionSmallChunk 4 10 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exception_small_4_20 : exceptionSmallChunk 4 20 10=true := by decide +kernel

theorem exceptionSmallChunk_sound {a start count b : ℕ}
    (h : exceptionSmallChunk a start count=true) (hb₀ : start ≤ b) (hb₁ : b < start+count) :
    correctedPairFast (spiderCoeffs a b 0) (spiderCoeffs (a-1) (b+1) 0)=true := by
  unfold exceptionSmallChunk at h
  have hh := List.all_eq_true.mp h (b-start) (List.mem_range.mpr (by omega))
  rwa [show start+(b-start)=b by omega] at hh

theorem exceptionSmall_pair (a b : ℕ) (ha : a=3 ∨ a=4) (hb : b < 30) :
    correctedPairFast (spiderCoeffs a b 0) (spiderCoeffs (a-1) (b+1) 0)=true := by
  rcases ha with rfl | rfl
  · by_cases h : b < 10
    · exact exceptionSmallChunk_sound exception_small_3_0 (by omega) (by omega)
    · by_cases h' : b < 20
      · exact exceptionSmallChunk_sound exception_small_3_10 (by omega) (by omega)
      · exact exceptionSmallChunk_sound exception_small_3_20 (by omega) (by omega)
  · by_cases h : b < 10
    · exact exceptionSmallChunk_sound exception_small_4_0 (by omega) (by omega)
    · by_cases h' : b < 20
      · exact exceptionSmallChunk_sound exception_small_4_10 (by omega) (by omega)
      · exact exceptionSmallChunk_sound exception_small_4_20 (by omega) (by omega)

end ShortSpider
