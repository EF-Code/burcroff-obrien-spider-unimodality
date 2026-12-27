import ShortSpider.MaskedChunkCertificate
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem MaskedBase_508_000 : baseChunk 509 508 0=true := by decide +kernel
end ShortSpider.Exact
