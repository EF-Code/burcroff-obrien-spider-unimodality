import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_000 : decodedBaseChunk 4 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_005 : decodedBaseChunk 4 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_010 : decodedBaseChunk 4 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_015 : decodedBaseChunk 4 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_020 : decodedBaseChunk 4 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_025 : decodedBaseChunk 4 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_030 : decodedBaseChunk 4 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_035 : decodedBaseChunk 4 35 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_040 : decodedBaseChunk 4 40 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_045 : decodedBaseChunk 4 45 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_004_050 : decodedBaseChunk 4 50 3=true := by decide +kernel
theorem PackedBaseRow_004 : (List.range 53).all (fun a=>Exact.linearBaseCase a 4)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 0 5 base_chunk_004_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 5 5 base_chunk_004_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 10 5 base_chunk_004_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 15 5 base_chunk_004_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 20 5 base_chunk_004_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 25 5 base_chunk_004_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 30 5 base_chunk_004_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 35 5 base_chunk_004_035 (a-35) (by omega)
  by_cases h40 : a < 45
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 40 5 base_chunk_004_040 (a-40) (by omega)
  by_cases h45 : a < 50
  · have he : 45+(a-45)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 45 5 base_chunk_004_045 (a-45) (by omega)
  by_cases h50 : a < 53
  · have he : 50+(a-50)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 4 50 3 base_chunk_004_050 (a-50) (by omega)
  omega
end ShortSpider.Packed
