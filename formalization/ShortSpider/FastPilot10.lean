import ShortSpider.FastChecks
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bridgeFast10 : bridgeFast 10 = true := by decide +kernel
#print axioms bridgeFast10
end ShortSpider.Exact
