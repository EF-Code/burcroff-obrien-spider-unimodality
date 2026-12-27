import ShortSpider.StrongMask
import ShortSpider.Certificate.MaskedBase_505_000_000
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem StrongRow_505 : strongMaskedRow 540 505=true := by
  apply strongMaskedRow_of_prefix 540 505 1
  · right; decide +kernel
  · intro block hb
    have he : block=0 := by norm_num [chunkCount] at hb; omega
    subst block
    exact MaskedBase_505_000
  · left; apply strongCorrectionMask_high; decide
end ShortSpider.Exact
