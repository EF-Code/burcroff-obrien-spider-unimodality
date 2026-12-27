import ShortSpider.NativeCore

namespace ShortSpider.NativeCore

def tightMask (a c : Nat) : Bool :=
  decide (300≤a+2*c ∧ 880*(38*(a+c+1)+17)*9^a*139^c < 9*11^a*143^c)

def maskedBaseCase (a c : Nat) : Bool := tightMask a c || linearBaseCase a c

def maskedCorrectionCase (b c : Nat) : Bool :=
  (tightMask 0 c && tightMask 1 c) || linearCorrectionCase b c

def maskedRow (bound c : Nat) : Bool :=
  (List.range (bound-c)).all (fun a => maskedBaseCase a c) &&
  (List.range (c+5)).all (fun b => maskedCorrectionCase b c)

def maskedBridge (bound : Nat) : Bool := (List.range bound).all (maskedRow bound)

end ShortSpider.NativeCore
