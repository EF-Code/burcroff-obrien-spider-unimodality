import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_089_000 : decodedBaseChunk 89 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_089_005 : decodedBaseChunk 89 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_089_010 : decodedBaseChunk 89 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_089_015 : decodedBaseChunk 89 15 3=true := by decide +kernel
theorem PackedBaseRow_089 : (List.range 18).all (fun a=>Exact.linearBaseCase a 89)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 89 0 5 base_chunk_089_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 89 5 5 base_chunk_089_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 89 10 5 base_chunk_089_010 (a-10) (by omega)
  by_cases h15 : a < 18
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 89 15 3 base_chunk_089_015 (a-15) (by omega)
  omega
end ShortSpider.Packed
