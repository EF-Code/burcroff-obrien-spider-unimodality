import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_022_030 : decodedBaseChunk 22 30 5=true := by decide +kernel
end ShortSpider.NativeCore
