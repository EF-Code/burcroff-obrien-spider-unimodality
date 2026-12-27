import ShortSpider.NativeMasked
namespace ShortSpider.NativeCore

def halfMask (a c : Nat) : Bool :=
  decide (300≤a+2*c ∧ 1040*(38*(a+c+1)+17)*9^a*205^c < 9*13^a*221^c)

def strongCorrectionMask (c : Nat) : Bool :=
  (tightMask 0 c && tightMask 1 c) || (halfMask 0 c && halfMask 1 c)

def strongCorrectionCase (b c : Nat) : Bool :=
  strongCorrectionMask c || linearCorrectionCase b c

def strongMaskedRow (bound c : Nat) : Bool :=
  (List.range (bound-c)).all (fun a=>maskedBaseCase a c) &&
  (List.range (c+5)).all (fun b=>strongCorrectionCase b c)

def strongMaskedBridge (bound : Nat) : Bool := (List.range bound).all (strongMaskedRow bound)
end ShortSpider.NativeCore
