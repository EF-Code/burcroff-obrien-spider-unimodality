import ShortSpider.NativeCore
namespace ShortSpider.NativeCore
def decode (w : Nat) : Nat→Nat→List Int
  | 0,_ => []
  | n+1,x => (x % (2^w) : Nat)::decode w n (x >>> w)

def packedUncorrected (a b c B : Nat) : Nat :=
  (1+B)^(a+c)*(1+2*B)^(b+c)+B*(1+2*B)^b*(1+3*B+B^2)^c

def uncLength (a b c : Nat) : Nat := max (1+a+b+2*c) (2+b+2*c)

def decodedCoeffs (a b c : Nat) : List Int :=
  let m := a+b+2*c
  let w := 2*m+3
  decode w (uncLength a b c) (packedUncorrected a b c (2^w))

def decodedBaseCase (a c : Nat) : Bool :=
  let f := decodedCoeffs a 0 c
  lcScan f &&
  lrPairFast f (decodedCoeffs (a+1) 0 c) false &&
  (if a>0 then lrPairFast f (decodedCoeffs (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairFast (decodedCoeffs a 1 c) (decodedCoeffs a 0 (c+1)) false

def decodedBaseChunk (c start count : Nat) : Bool :=
  (List.range count).all (fun i=>decodedBaseCase (start+i) c)

end ShortSpider.NativeCore
