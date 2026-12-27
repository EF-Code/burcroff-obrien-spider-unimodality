import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_000 : decodedBaseChunk 58 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_005 : decodedBaseChunk 58 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_010 : decodedBaseChunk 58 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_015 : decodedBaseChunk 58 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_020 : decodedBaseChunk 58 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_025 : decodedBaseChunk 58 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_030 : decodedBaseChunk 58 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_058_035 : decodedBaseChunk 58 35 3=true := by decide +kernel
theorem PackedBaseRow_058 : (List.range 38).all (fun a=>Exact.linearBaseCase a 58)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 0 5 base_chunk_058_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 5 5 base_chunk_058_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 10 5 base_chunk_058_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 15 5 base_chunk_058_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 20 5 base_chunk_058_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 25 5 base_chunk_058_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 30 5 base_chunk_058_030 (a-30) (by omega)
  by_cases h35 : a < 38
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 58 35 3 base_chunk_058_035 (a-35) (by omega)
  omega
end ShortSpider.Packed
