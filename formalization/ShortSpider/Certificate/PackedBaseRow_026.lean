import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_000 : decodedBaseChunk 26 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_005 : decodedBaseChunk 26 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_010 : decodedBaseChunk 26 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_015 : decodedBaseChunk 26 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_020 : decodedBaseChunk 26 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_025 : decodedBaseChunk 26 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_030 : decodedBaseChunk 26 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_035 : decodedBaseChunk 26 35 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_026_040 : decodedBaseChunk 26 40 2=true := by decide +kernel
theorem PackedBaseRow_026 : (List.range 42).all (fun a=>Exact.linearBaseCase a 26)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 0 5 base_chunk_026_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 5 5 base_chunk_026_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 10 5 base_chunk_026_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 15 5 base_chunk_026_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 20 5 base_chunk_026_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 25 5 base_chunk_026_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 30 5 base_chunk_026_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 35 5 base_chunk_026_035 (a-35) (by omega)
  by_cases h40 : a < 42
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 26 40 2 base_chunk_026_040 (a-40) (by omega)
  omega
end ShortSpider.Packed
