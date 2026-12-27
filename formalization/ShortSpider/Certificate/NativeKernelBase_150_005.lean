import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_150_005 : decodedBaseChunk 150 5 2=true := by decide +kernel
end ShortSpider.NativeCore
