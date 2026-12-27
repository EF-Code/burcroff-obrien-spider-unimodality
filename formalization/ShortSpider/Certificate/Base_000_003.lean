import ShortSpider.ChunkCertificate
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Base_000_003 : baseChunk 540 0 3=true := by decide +kernel
end ShortSpider.Exact
