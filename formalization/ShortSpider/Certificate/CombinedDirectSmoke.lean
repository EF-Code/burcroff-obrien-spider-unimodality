import ShortSpider.Certificate.PackedBaseRow_000
import ShortSpider.Certificate.PackedBaseRow_001
import ShortSpider.Certificate.PackedAllCorrections
import ShortSpider.CombinedChunkCertificate
namespace ShortSpider.Exact
theorem directSmoke (c : ℕ) (hc : c<2) : maskedRow_combined 540 c=true := by
  interval_cases c
  · exact combinedRow_of_prefix 540 0 61 (Or.inr (by decide +kernel)) Packed.PackedBaseRow_000 (Or.inr (Packed.finiteCorrections_complete 0 (by decide)))
  · exact combinedRow_of_prefix 540 1 59 (Or.inr (by decide +kernel)) Packed.PackedBaseRow_001 (Or.inr (Packed.finiteCorrections_complete 1 (by decide)))
end ShortSpider.Exact
