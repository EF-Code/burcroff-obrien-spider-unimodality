import ShortSpider.ChunkCertificate
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Base_100_000 : baseChunk 540 100 0=true := by decide +kernel
end ShortSpider.Exact
