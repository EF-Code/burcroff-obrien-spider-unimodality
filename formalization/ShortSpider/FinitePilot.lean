import ShortSpider.FiniteChecks

namespace ShortSpider.Exact

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bridgeCheck10 : bridgeCheck 10 = true := by decide +kernel

theorem bridge10 :
    (∀ a c, a+c<10 → baseCaseCheck a c = true) ∧
    (∀ b c, c<10 → b<c+5 → correctionCaseCheck b c = true) :=
  bridgeCheck_sound bridgeCheck10

#print axioms bridgeCheck10
#print axioms bridge10

end ShortSpider.Exact
