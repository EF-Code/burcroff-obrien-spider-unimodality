import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_000 : decodedBaseChunk 3 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_005 : decodedBaseChunk 3 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_010 : decodedBaseChunk 3 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_015 : decodedBaseChunk 3 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_020 : decodedBaseChunk 3 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_025 : decodedBaseChunk 3 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_030 : decodedBaseChunk 3 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_035 : decodedBaseChunk 3 35 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_040 : decodedBaseChunk 3 40 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_045 : decodedBaseChunk 3 45 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_003_050 : decodedBaseChunk 3 50 5=true := by decide +kernel
theorem PackedBaseRow_003 : (List.range 55).all (fun a=>Exact.linearBaseCase a 3)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 0 5 base_chunk_003_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 5 5 base_chunk_003_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 10 5 base_chunk_003_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 15 5 base_chunk_003_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 20 5 base_chunk_003_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 25 5 base_chunk_003_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 30 5 base_chunk_003_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 35 5 base_chunk_003_035 (a-35) (by omega)
  by_cases h40 : a < 45
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 40 5 base_chunk_003_040 (a-40) (by omega)
  by_cases h45 : a < 50
  · have he : 45+(a-45)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 45 5 base_chunk_003_045 (a-45) (by omega)
  by_cases h50 : a < 55
  · have he : 50+(a-50)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 3 50 5 base_chunk_003_050 (a-50) (by omega)
  omega
end ShortSpider.Packed
