import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_018_005 : decodedBaseChunk 18 5 5=true := by decide +kernel
end ShortSpider.NativeCore
