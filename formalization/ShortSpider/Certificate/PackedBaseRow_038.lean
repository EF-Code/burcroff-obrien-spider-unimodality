import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PackedBaseRow_038 : (List.range 41).all (fun a=>Exact.linearBaseCase a 38)=true := by
  rw [← decodedBaseRow_eq]
  decide +kernel
end ShortSpider.Packed
