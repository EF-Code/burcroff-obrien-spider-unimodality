import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_111_000 : decodedBaseChunk 111 0 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_111_005 : decodedBaseChunk 111 5 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_111_010 : decodedBaseChunk 111 10 4=true := by decide +kernel
theorem PackedBaseRow_111 : (List.range 14).all (fun a=>Exact.linearBaseCase a 111)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
  by_cases h0 : a < 5
  · have he : 0+(a-0)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 111 0 5 base_chunk_111_000 (a-0) (by omega)
  by_cases h5 : a < 10
  · have he : 5+(a-5)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 111 5 5 base_chunk_111_005 (a-5) (by omega)
  by_cases h10 : a < 14
  · have he : 10+(a-10)=a := by omega
    rw [← he]
    exact decodedBaseChunk_sound 111 10 4 base_chunk_111_010 (a-10) (by omega)
  omega
end ShortSpider.Packed
