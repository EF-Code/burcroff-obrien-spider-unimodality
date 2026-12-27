import Init

namespace ShortSpider.NativeCore

def get (p : List Int) (k : Nat) : Int := p.getD k 0

def pad (p : List Int) (n : Nat) : List Int := p ++ List.replicate n 0

def sh (p : List Int) (n : Nat) : List Int := List.replicate n 0 ++ p

def zipPad (f : Int → Int → Int) (p q : List Int) : List Int :=
  List.zipWith f (pad p (q.length-p.length)) (pad q (p.length-q.length))

def lcScan : List Int → Bool
  | x::y::z::xs => decide (x*z ≤ y^2) && lcScan (y::z::xs)
  | _ => true

def lrScan : List Int → List Int → Bool
  | x::x'::xs, y::y'::ys => decide (x'*y≤x*y') && lrScan (x'::xs) (y'::ys)
  | _,_ => true

def lrFast (p q : List Int) : Bool :=
  lrScan (pad p (q.length-p.length)) (pad q (p.length-q.length))

def modeScan : List Int → Nat → Bool
  | [],_ => true
  | [x],m => if m=0 then decide (0≤x) else decide (x≤0)
  | x::y::xs,m =>
      (if m=0 then decide (y≤x) else decide (x≤y)) && modeScan (y::xs) (m-1)

def candidateFast (p : List Int) : Nat :=
  (((p.foldl (fun (state : Nat × Nat × Int) x =>
      if state.2.2 < x then (state.1+1,state.1,x)
      else (state.1+1,state.2.1,state.2.2)) (0,0,0))).2.1)

def firstModeFast (p : List Int) (m : Nat) : Bool :=
  modeScan p m && decide (0<get p m ∧ (m=0 ∨ get p (m-1)<get p m))

def correctedPairFast (p q : List Int) : Bool :=
  let i := candidateFast p
  let j := candidateFast q
  firstModeFast p i && firstModeFast q j && decide (i ≤ j ∧ j ≤ i+1)

def lrPairFast (p q : List Int) (exceptional : Bool) : Bool :=
  (exceptional || lrFast p q) && lrFast q (sh p 1)

def combineRelaxed (r q : List Int) : List Int := zipPad (·+·) r (sh q 1)

def recCoeffs (next : Nat→Int→Int→Int→Int) : Nat→Nat→Int→Int→Int→List Int
  | 0,_,_,_,_ => []
  | n+1,i,x,y,z => x::recCoeffs next n (i+1) (next i x y z) x y

def nextRef (q p i : Nat) (x y _z : Int) : Int :=
  (((q:Int)+2*(p:Int)-3*(i:Int))*x+(2*((q:Int)+(p:Int))-2*((i:Int)-1))*y)/((i:Int)+1)

def nextSwitch (b c i : Nat) (x y z : Int) : Int :=
  ((2*(b:Int)+3*(c:Int)-5*(i:Int))*x+
   (6*(b:Int)+8*(c:Int)-7*((i:Int)-1))*y+
   (2*(b:Int)+4*(c:Int)-2*((i:Int)-2))*z)/((i:Int)+1)

def weightedLinear (q p : Nat) : List Int := recCoeffs (nextRef q p) (q+p+1) 0 1 0 0

def switchedLinear (b c : Nat) : List Int := recCoeffs (nextSwitch b c) (b+2*c+1) 0 1 0 0

def uncorrectedLinear (a b c : Nat) : List Int :=
  combineRelaxed (weightedLinear (a+c) (b+c)) (switchedLinear b c)

def spiderLinear (a b c : Nat) : List Int :=
  if a=0 then zipPad (·-·) (uncorrectedLinear a b c) (sh (sh (weightedLinear c 0) (b+c)) 1)
  else uncorrectedLinear a b c

def linearBaseCase (a c : Nat) : Bool :=
  let f := uncorrectedLinear a 0 c
  lcScan f &&
  lrPairFast f (uncorrectedLinear (a+1) 0 c) false &&
  (if a>0 then lrPairFast f (uncorrectedLinear (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairFast (uncorrectedLinear a 1 c) (uncorrectedLinear a 0 (c+1)) false

def linearCorrectionCase (b c : Nat) : Bool :=
  correctedPairFast (spiderLinear 0 b c) (spiderLinear 1 b c) &&
  correctedPairFast (spiderLinear 1 b c) (spiderLinear 0 (b+1) c) &&
  (if b>0 then correctedPairFast (spiderLinear 0 b c) (spiderLinear 0 (b-1) (c+1))
    else true)

def linearRow (bound c : Nat) : Bool :=
  (List.range (bound-c)).all (fun a=>linearBaseCase a c) &&
  (List.range (c+5)).all (fun b=>linearCorrectionCase b c)

def linearBridge (bound : Nat) : Bool := (List.range bound).all (linearRow bound)

end ShortSpider.NativeCore
