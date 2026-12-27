import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_032_040 : decodedBaseChunk 32 40 1=true := by decide +kernel
end ShortSpider.NativeCore
