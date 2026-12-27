import ShortSpider.CombinedChunkCertificate
import ShortSpider.Certificate.PackedBaseRow_000
import ShortSpider.Certificate.PackedCorrectionRow_000
namespace ShortSpider.Exact
theorem CombinedRow_000 : maskedRow_combined 540 0=true := by
  apply combinedRow_of_prefix 540 0 61
  · right; decide +kernel
  · exact Packed.PackedBaseRow_000
  · right; exact Packed.PackedCorrectionRow_000
end ShortSpider.Exact
