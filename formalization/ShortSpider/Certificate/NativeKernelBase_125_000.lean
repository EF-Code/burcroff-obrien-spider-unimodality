import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_125_000 : decodedBaseChunk 125 0 5=true := by decide +kernel
end ShortSpider.NativeCore
