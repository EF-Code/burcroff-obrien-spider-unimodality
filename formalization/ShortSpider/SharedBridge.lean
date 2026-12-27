import ShortSpider.FastChecks

namespace ShortSpider.Exact
open Polynomial

@[simp] theorem length_mul1 (w : ℤ) (p : List ℤ) : (mul1 w p).length=p.length+1 := by
  simp [mul1,List.length_zipWith]
  omega

@[simp] theorem length_mul2 (u v : ℤ) (p : List ℤ) : (mul2 u v p).length=p.length+2 := by
  simp [mul2,List.length_zipWith]
  omega

@[simp] theorem length_powMul1 (w : ℤ) (n : ℕ) (p : List ℤ) :
    (powMul1 w n p).length=p.length+n := by
  induction n with
  | zero => simp [powMul1]
  | succ n ih => simp [powMul1,ih,Nat.add_assoc]

@[simp] theorem length_powMul2 (u v : ℤ) (n : ℕ) (p : List ℤ) :
    (powMul2 u v n p).length=p.length+2*n := by
  induction n with
  | zero => simp [powMul2]
  | succ n ih => simp [powMul2,ih,show p.length+2*(n+1)=p.length+2*n+2 by omega]

@[simp] theorem length_zipPad (f : ℤ→ℤ→ℤ) (p q : List ℤ) :
    (zipPad f p q).length=max p.length q.length := by
  simp [zipPad,List.length_zipWith]
  omega

@[simp] theorem length_refCoeffs (a b c : ℕ) : (refCoeffs a b c).length=1+a+b+2*c := by
  simp [refCoeffs]
  omega

@[simp] theorem length_relaxedCoeffs (b c : ℕ) : (relaxedCoeffs b c).length=1+b+2*c := by
  simp [relaxedCoeffs]

@[simp] theorem length_correctionCoeffs (b c : ℕ) : (correctionCoeffs b c).length=1+b+2*c := by
  simp [correctionCoeffs]
  omega

@[simp] theorem length_uncorrectedCoeffs (a b c : ℕ) :
    (uncorrectedCoeffs a b c).length=max (1+a+b+2*c) (2+b+2*c) := by
  simp [uncorrectedCoeffs]
  omega

theorem list_eq_of_represents {p q : List ℤ} {P : Polynomial ℤ}
    (hp : Represents p P) (hq : Represents q P) (hlen : p.length=q.length) : p=q := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have hh := (hp i).trans (hq i).symm
  simpa [get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using hh

theorem ref_mul_low (a b c : ℕ) :
    mul1 1 (refCoeffs a b c)=refCoeffs (a+1) b c := by
  have h := represents_mul1 (represents_ref a b c) 1
  have he : (((1+X):Polynomial ℤ)^(a+c)*(1+2*X)^(b+c))*(1+C 1*X) =
      (1+X)^((a+1)+c)*(1+2*X)^(b+c) := by
    rw [show a+1+c=a+c+1 by omega,pow_succ,C_1,one_mul]
    ring
  rw [he] at h
  exact list_eq_of_represents h (represents_ref (a+1) b c) (by simp; omega)

theorem ref_mul_pair (a b c : ℕ) :
    mul2 3 2 (refCoeffs a b c)=refCoeffs a b (c+1) := by
  have h := represents_mul2 (represents_ref a b c) 3 2
  have he : (((1+X):Polynomial ℤ)^(a+c)*(1+2*X)^(b+c))*(1+C 3*X+C 2*X^2) =
      (1+X)^(a+(c+1))*(1+2*X)^(b+(c+1)) := by
    rw [show a+(c+1)=a+c+1 by omega,show b+(c+1)=b+c+1 by omega,pow_succ,pow_succ]
    norm_num
    ring
  rw [he] at h
  exact list_eq_of_represents h (represents_ref a b (c+1)) (by simp; omega)

theorem ref_mul_high (a b c : ℕ) :
    mul1 2 (refCoeffs a b c)=refCoeffs a (b+1) c := by
  have h := represents_mul1 (represents_ref a b c) 2
  have he : (((1+X):Polynomial ℤ)^(a+c)*(1+2*X)^(b+c))*(1+C 2*X) =
      (1+X)^(a+c)*(1+2*X)^((b+1)+c) := by
    rw [show b+1+c=b+c+1 by omega,pow_succ]
    norm_num
    ring
  rw [he] at h
  exact list_eq_of_represents h (represents_ref a (b+1) c) (by simp; omega)

theorem relaxed_mul_pair (b c : ℕ) :
    mul2 3 1 (relaxedCoeffs b c)=relaxedCoeffs b (c+1) := rfl

theorem relaxed_mul_high (b c : ℕ) :
    mul1 2 (relaxedCoeffs b c)=relaxedCoeffs (b+1) c := by
  have h := represents_mul1 (represents_relaxed b c) 2
  have he : (((1+2*X):Polynomial ℤ)^b*(1+3*X+X^2)^c)*(1+C 2*X) =
      (1+2*X)^(b+1)*(1+3*X+X^2)^c := by
    rw [pow_succ]
    norm_num
    ring
  rw [he] at h
  exact list_eq_of_represents h (represents_relaxed (b+1) c) (by simp; omega)

theorem uncorrected_mul_high (a b c : ℕ) :
    mul1 2 (uncorrectedCoeffs a b c)=uncorrectedCoeffs a (b+1) c := by
  have h := represents_mul1 (represents_uncorrected a b c) 2
  have he : (((1+X):Polynomial ℤ)^(a+c)*(1+2*X)^(b+c)+X*((1+2*X)^b*(1+3*X+X^2)^c))*(1+C 2*X) =
      (1+X)^(a+c)*(1+2*X)^((b+1)+c)+X*((1+2*X)^(b+1)*(1+3*X+X^2)^c) := by
    rw [show b+1+c=b+c+1 by omega,pow_succ,pow_succ]
    norm_num
    ring
  rw [he] at h
  apply list_eq_of_represents h (represents_uncorrected a (b+1) c)
  simp
  omega

def combineRelaxed (r q : List ℤ) : List ℤ := zipPad (·+·) r (sh q 1)

def sharedBaseCase (a c : ℕ) (rprev r q qnext : List ℤ) : Bool :=
  let f := combineRelaxed r q
  let fnext := combineRelaxed (mul1 1 r) q
  lcScan f &&
  lrPairFast f fnext false &&
  (if a>0 then lrPairFast f (mul1 2 (combineRelaxed rprev q))
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairFast (mul1 2 f) (combineRelaxed (mul2 3 2 r) qnext) false

theorem sharedBaseCase_eq (a c : ℕ) :
    sharedBaseCase a c (refCoeffs (a-1) 0 c) (refCoeffs a 0 c)
      (relaxedCoeffs 0 c) (relaxedCoeffs 0 (c+1))=baseCaseFast a c := by
  unfold sharedBaseCase
  rw [ref_mul_low,ref_mul_pair]
  change (lcScan (uncorrectedCoeffs a 0 c) &&
    lrPairFast (uncorrectedCoeffs a 0 c) (uncorrectedCoeffs (a+1) 0 c) false &&
    (if a>0 then lrPairFast (uncorrectedCoeffs a 0 c)
      (mul1 2 (uncorrectedCoeffs (a-1) 0 c)) (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
    lrPairFast (mul1 2 (uncorrectedCoeffs a 0 c)) (uncorrectedCoeffs a 0 (c+1)) false) = _
  rw [uncorrected_mul_high,uncorrected_mul_high]
  rfl

def sharedBaseLoop (c : ℕ) : ℕ→ℕ→List ℤ→List ℤ→List ℤ→List ℤ→Bool
  | 0,_,_,_,_,_ => true
  | n+1,a,rprev,r,q,qnext =>
    sharedBaseCase a c rprev r q qnext &&
      sharedBaseLoop c n (a+1) r (mul1 1 r) q qnext

def sharedBaseChunk (c start count : ℕ) : Bool :=
  sharedBaseLoop c count start (refCoeffs (start-1) 0 c) (refCoeffs start 0 c)
    (relaxedCoeffs 0 c) (relaxedCoeffs 0 (c+1))

theorem sharedBaseChunk_eq (c start count : ℕ) :
    sharedBaseChunk c start count=(List.range count).all (fun j => baseCaseFast (start+j) c) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    unfold sharedBaseChunk sharedBaseLoop
    rw [sharedBaseCase_eq,ref_mul_low]
    change (baseCaseFast start c && sharedBaseChunk c (start+1) count) = _
    rw [ih,List.range_succ_eq_map]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Function.comp_def,Nat.succ_eq_add_one]

theorem correction_shift (b c : ℕ) :
    sh (correctionCoeffs b c) 1=correctionCoeffs (b+1) c := by
  unfold correctionCoeffs sh
  rw [← List.append_assoc,← List.replicate_add]
  rw [show 1+(b+c)=b+1+c by omega]

theorem correction_mul_low (b c : ℕ) (hb : 0 < b) :
    mul1 1 (correctionCoeffs b c)=correctionCoeffs (b-1) (c+1) := by
  have h := represents_mul1 (represents_correction b c) 1
  have he : (((X:Polynomial ℤ)^(b+c)*(1+X)^c)*(1+C 1*X)) =
      X^(b-1+(c+1))*(1+X)^(c+1) := by
    rw [show b-1+(c+1)=b+c by omega,pow_succ,C_1,one_mul,mul_assoc]
  rw [he] at h
  exact list_eq_of_represents h (represents_correction (b-1) (c+1)) (by simp; omega)

def combineCorrected (r q corr : List ℤ) : List ℤ :=
  zipPad (·-·) (combineRelaxed r q) (sh corr 1)

def sharedCorrectionCase (b c : ℕ) (rprev r qprev q corr : List ℤ) : Bool :=
  let f := combineCorrected r q corr
  let fa := combineRelaxed (mul1 1 r) q
  let fb := combineCorrected (mul1 2 r) (mul1 2 q) (sh corr 1)
  correctedPairFast f fa && correctedPairFast fa fb &&
  (if b>0 then correctedPairFast f
    (combineCorrected (mul2 3 2 rprev) (mul2 3 1 qprev) (mul1 1 corr))
    else true)

theorem sharedCorrectionCase_eq (b c : ℕ) :
    sharedCorrectionCase b c (refCoeffs 0 (b-1) c) (refCoeffs 0 b c)
      (relaxedCoeffs (b-1) c) (relaxedCoeffs b c) (correctionCoeffs b c)=correctionCaseFast b c := by
  unfold sharedCorrectionCase
  rw [ref_mul_low,ref_mul_high,relaxed_mul_high,correction_shift,ref_mul_pair,relaxed_mul_pair]
  dsimp only
  by_cases hb : 0 < b
  · rw [if_pos hb,correction_mul_low b c hb]
    unfold correctionCaseFast
    rw [if_pos hb]
    rfl
  · rw [if_neg hb]
    unfold correctionCaseFast
    rw [if_neg hb]
    rfl

def sharedCorrectionLoop (c : ℕ) :
    ℕ→ℕ→List ℤ→List ℤ→List ℤ→List ℤ→List ℤ→Bool
  | 0,_,_,_,_,_,_ => true
  | n+1,b,rprev,r,qprev,q,corr =>
    sharedCorrectionCase b c rprev r qprev q corr &&
      sharedCorrectionLoop c n (b+1) r (mul1 2 r) q (mul1 2 q) (sh corr 1)

def sharedCorrectionChunk (c start count : ℕ) : Bool :=
  sharedCorrectionLoop c count start (refCoeffs 0 (start-1) c) (refCoeffs 0 start c)
    (relaxedCoeffs (start-1) c) (relaxedCoeffs start c) (correctionCoeffs start c)

theorem sharedCorrectionChunk_eq (c start count : ℕ) :
    sharedCorrectionChunk c start count=(List.range count).all (fun j => correctionCaseFast (start+j) c) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    unfold sharedCorrectionChunk sharedCorrectionLoop
    rw [sharedCorrectionCase_eq,ref_mul_high,relaxed_mul_high,correction_shift]
    change (correctionCaseFast start c && sharedCorrectionChunk c (start+1) count) = _
    rw [ih,List.range_succ_eq_map]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Function.comp_def,Nat.succ_eq_add_one]

def sharedRow (bound c : ℕ) : Bool :=
  sharedBaseChunk c 0 (bound-c) && sharedCorrectionChunk c 0 (c+5)

theorem sharedRow_eq (bound c : ℕ) : sharedRow bound c=rowFast bound c := by
  unfold sharedRow rowFast
  rw [sharedBaseChunk_eq,sharedCorrectionChunk_eq]
  simp

def sharedBridge (bound : ℕ) : Bool := (List.range bound).all (sharedRow bound)

theorem sharedBridge_eq (bound : ℕ) : sharedBridge bound=bridgeFast bound := by
  unfold sharedBridge bridgeFast
  have h : sharedRow bound=rowFast bound := funext (sharedRow_eq bound)
  rw [h]

end ShortSpider.Exact
