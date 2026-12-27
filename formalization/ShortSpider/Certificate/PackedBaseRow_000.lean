import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PackedBaseRow_000 : (List.range 61).all (fun a=>Exact.linearBaseCase a 0)=true := by
  rw [← decodedBaseRow_eq]
  decide +kernel
end ShortSpider.Packed
