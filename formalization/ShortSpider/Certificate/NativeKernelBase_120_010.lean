import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_120_010 : decodedBaseChunk 120 10 2=true := by decide +kernel
end ShortSpider.NativeCore
