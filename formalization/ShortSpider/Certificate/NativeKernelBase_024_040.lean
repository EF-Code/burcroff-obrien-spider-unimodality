import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_024_040 : decodedBaseChunk 24 40 2=true := by decide +kernel
end ShortSpider.NativeCore
