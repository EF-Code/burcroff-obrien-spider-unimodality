import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_123_010 : decodedBaseChunk 123 10 2=true := by decide +kernel
end ShortSpider.NativeCore
