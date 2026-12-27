import ShortSpider.MaskedChunkCertificate
namespace ShortSpider.Exact
theorem MaskedBase_000_000 : baseChunk 300 0 0=true := baseChunk_from_pilot _ _ _ (by decide)
theorem MaskedBase_000_001 : baseChunk 300 0 1=true := baseChunk_from_pilot _ _ _ (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem MaskedBase_000_002 : baseChunk 300 0 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem MaskedBase_000_003 : baseChunk 300 0 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem MaskedBase_000_004 : baseChunk 300 0 4=true := by decide +kernel
end ShortSpider.Exact
