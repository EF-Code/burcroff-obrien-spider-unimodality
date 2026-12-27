import ShortSpider.NativeMasked
namespace ShortSpider.NativeCore
def halfMask_wide (a c : Nat) : Bool :=
  decide (181≤a+2*c ∧ 1040*(44*(a+c+1)+20)*9^a*205^c < 9*13^a*221^c)
def maskedBaseCase_wide (a c : Nat) : Bool := halfMask_wide a c || linearBaseCase a c
def maskedCorrectionCase_wide (b c : Nat) : Bool := decide (181 ≤ c) || linearCorrectionCase b c
def maskedRow_wide (bound c : Nat) : Bool :=
  (List.range (bound-c)).all (fun a=>maskedBaseCase_wide a c) &&
  (List.range (c+5)).all (fun b=>maskedCorrectionCase_wide b c)
def maskedBridge_wide (bound : Nat) : Bool := (List.range bound).all (maskedRow_wide bound)
end ShortSpider.NativeCore
