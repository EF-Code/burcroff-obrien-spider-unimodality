import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_000 : decodedBaseChunk 9 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_005 : decodedBaseChunk 9 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_010 : decodedBaseChunk 9 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_015 : decodedBaseChunk 9 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_020 : decodedBaseChunk 9 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_025 : decodedBaseChunk 9 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_030 : decodedBaseChunk 9 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_035 : decodedBaseChunk 9 35 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_009_040 : decodedBaseChunk 9 40 4=true := by decide +kernel
theorem PackedBaseRow_009 : (List.range 44).all (fun a=>Exact.linearBaseCase a 9)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 0 5 base_chunk_009_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 5 5 base_chunk_009_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 10 5 base_chunk_009_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 15 5 base_chunk_009_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 20 5 base_chunk_009_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 25 5 base_chunk_009_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 30 5 base_chunk_009_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 35 5 base_chunk_009_035 (a-35) (by omega)
  by_cases h40 : a < 44
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 9 40 4 base_chunk_009_040 (a-40) (by omega)
  omega
end ShortSpider.Packed
