import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem NativeKernelBase_050_035 : decodedBaseChunk 50 35 4=true := by decide +kernel
end ShortSpider.NativeCore
