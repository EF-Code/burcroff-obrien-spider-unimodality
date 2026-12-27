import ShortSpider.PackedBase
namespace ShortSpider.Packed
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PackedBaseRow_105 : (List.range 15).all (fun a=>Exact.linearBaseCase a 105)=true := by
  rw [← decodedBaseRow_eq]
  decide +kernel
end ShortSpider.Packed
