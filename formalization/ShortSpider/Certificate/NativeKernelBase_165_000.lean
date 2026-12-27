import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_165_000 : decodedBaseChunk 165 0 4=true := by decide +kernel
end ShortSpider.NativeCore
