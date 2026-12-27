import ShortSpider.StrongMask
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem StrongRow_539 : strongMaskedRow 540 539=true := by
  apply strongMaskedRow_of_prefix 540 539 0
  · right; decide +kernel
  · intro block hb
    norm_num [chunkCount] at hb
  · left; decide +kernel
end ShortSpider.Exact
