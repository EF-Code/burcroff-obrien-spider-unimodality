import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_000 : decodedBaseChunk 5 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_005 : decodedBaseChunk 5 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_010 : decodedBaseChunk 5 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_015 : decodedBaseChunk 5 15 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_020 : decodedBaseChunk 5 20 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_025 : decodedBaseChunk 5 25 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_030 : decodedBaseChunk 5 30 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_035 : decodedBaseChunk 5 35 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_040 : decodedBaseChunk 5 40 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_045 : decodedBaseChunk 5 45 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_005_050 : decodedBaseChunk 5 50 1=true := by decide +kernel
theorem PackedBaseRow_005 : (List.range 51).all (fun a=>Exact.linearBaseCase a 5)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 0 5 base_chunk_005_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 5 5 base_chunk_005_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 10 5 base_chunk_005_010 (a-10) (by omega)
  by_cases h15 : a < 20
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 15 5 base_chunk_005_015 (a-15) (by omega)
  by_cases h20 : a < 25
  · have he : 20+(a-20)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 20 5 base_chunk_005_020 (a-20) (by omega)
  by_cases h25 : a < 30
  · have he : 25+(a-25)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 25 5 base_chunk_005_025 (a-25) (by omega)
  by_cases h30 : a < 35
  · have he : 30+(a-30)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 30 5 base_chunk_005_030 (a-30) (by omega)
  by_cases h35 : a < 40
  · have he : 35+(a-35)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 35 5 base_chunk_005_035 (a-35) (by omega)
  by_cases h40 : a < 45
  · have he : 40+(a-40)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 40 5 base_chunk_005_040 (a-40) (by omega)
  by_cases h45 : a < 50
  · have he : 45+(a-45)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 45 5 base_chunk_005_045 (a-45) (by omega)
  by_cases h50 : a < 51
  · have he : 50+(a-50)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 5 50 1 base_chunk_005_050 (a-50) (by omega)
  omega
end ShortSpider.Packed
