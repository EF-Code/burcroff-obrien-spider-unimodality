import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_045_000 : decodedBaseChunk 45 0 5=true := by decide +kernel
end ShortSpider.NativeCore
