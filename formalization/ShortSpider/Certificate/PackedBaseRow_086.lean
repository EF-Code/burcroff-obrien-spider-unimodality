import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_086_000 : decodedBaseChunk 86 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_086_005 : decodedBaseChunk 86 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_086_010 : decodedBaseChunk 86 10 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_086_015 : decodedBaseChunk 86 15 4=true := by decide +kernel
theorem PackedBaseRow_086 : (List.range 19).all (fun a=>Exact.linearBaseCase a 86)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 86 0 5 base_chunk_086_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 86 5 5 base_chunk_086_005 (a-5) (by omega)
  by_cases h10 : a < 15
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 86 10 5 base_chunk_086_010 (a-10) (by omega)
  by_cases h15 : a < 19
  · have he : 15+(a-15)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 86 15 4 base_chunk_086_015 (a-15) (by omega)
  omega
end ShortSpider.Packed
