import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_043_020 : decodedBaseChunk 43 20 5=true := by decide +kernel
end ShortSpider.NativeCore
