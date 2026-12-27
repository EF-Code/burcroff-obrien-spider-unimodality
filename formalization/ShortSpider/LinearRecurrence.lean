import ShortSpider.SharedBridge
import ShortSpider.ReferenceCurvature

namespace ShortSpider
open Polynomial

/-- Logarithmic derivative identity of the weighted two-type product.
This gives an O(degree) coefficient recurrence instead of multiplying
all repeated factors independently. -/
theorem weighted_diff_identity (q p : ℕ) :
    (1+3*X+2*X^2)*derivative (weighted q p) =
      (C ((q:ℤ)+2*(p:ℤ))+C (2*((q:ℤ)+(p:ℤ)))*X)*weighted q p := by
  have hl : C (q:ℤ)*lowRest q p*low=C (q:ℤ)*weighted q p := by
    by_cases hq : q=0
    · subst q; simp
    · rw [mul_assoc,← weighted_split_low q p (by omega)]
  have hh : C (2*(p:ℤ))*highRest q p*high=C (2*(p:ℤ))*weighted q p := by
    by_cases hp : p=0
    · subst p; simp
    · rw [mul_assoc,← weighted_split_high q p (by omega)]
  rw [weighted_derivative,← fullPair_eq,fullPair,mul_add]
  have he₁ : low*high*(C (q:ℤ)*lowRest q p) = high*(C (q:ℤ)*lowRest q p*low) := by ring
  have he₂ : low*high*(C (2*(p:ℤ))*highRest q p) = low*(C (2*(p:ℤ))*highRest q p*high) := by ring
  rw [he₁,he₂,hl,hh]
  unfold low high
  simp only [C_add,C_mul]
  norm_num
  ring

/-- The switched polynomial's cubic denominator yields another linear
coefficient recurrence, retaining only three preceding ranks. -/
theorem switched_diff_identity (b c : ℕ) :
    (1+5*X+7*X^2+2*X^3)*derivative (switched b c) =
      (C (2*(b:ℤ)+3*(c:ℤ))+C (6*(b:ℤ)+8*(c:ℤ))*X+
        C (2*(b:ℤ)+4*(c:ℤ))*X^2)*switched b c := by
  let P := switched b c
  have hder : derivative P =
      C (2*(b:ℤ))*high^(b-1)*paired^c+
      C (c:ℤ)*(3+2*X)*high^b*paired^(c-1) := by
    unfold P switched high paired
    simp [derivative_mul,derivative_pow,derivative_add,derivative_X,derivative_C_mul,derivative_X_sq]
    ring
  have hb : C (2*(b:ℤ))*high^(b-1)*paired^c*high=C (2*(b:ℤ))*P := by
    by_cases he : b=0
    · subst b; simp
    · unfold P switched
      rw [show b=b-1+1 by omega,pow_succ]
      simp only [Nat.add_sub_cancel_right]
      ring
  have hc : C (c:ℤ)*(3+2*X)*high^b*paired^(c-1)*paired=C (c:ℤ)*(3+2*X)*P := by
    by_cases he : c=0
    · subst c; simp
    · unfold P switched
      rw [show c=c-1+1 by omega,pow_succ]
      simp only [Nat.add_sub_cancel_right]
      ring
  have hden : (1+5*X+7*X^2+2*X^3 : Polynomial ℤ)=high*paired := by
    unfold high paired; ring
  change (1+5*X+7*X^2+2*X^3)*derivative P=_
  rw [hden,hder,mul_add,
    show high*paired*(C (2*(b:ℤ))*high^(b-1)*paired^c)=paired*(C (2*(b:ℤ))*high^(b-1)*paired^c*high) by ring,
    show high*paired*(C (c:ℤ)*(3+2*X)*high^b*paired^(c-1))=high*(C (c:ℤ)*(3+2*X)*high^b*paired^(c-1)*paired) by ring,
    hb,hc]
  unfold high paired
  dsimp [P]
  simp only [C_add,C_mul]
  norm_num
  ring

theorem coeff_X_shift (P : Polynomial ℤ) (i : ℕ) :
    (X*P).coeff i=shift P.coeff i := by rw [mul_comm X,coeff_shift]

theorem coeff_X2_shift (P : Polynomial ℤ) (i : ℕ) :
    (X^2*P).coeff i=shift (shift P.coeff) i := by
  rw [show X^2*P=X*(X*P) by ring,coeff_X_shift]
  have h : (X*P).coeff=shift P.coeff := funext (coeff_X_shift P)
  rw [h]

theorem coeff_X3_shift (P : Polynomial ℤ) (i : ℕ) :
    (X^3*P).coeff i=shift (shift (shift P.coeff)) i := by
  rw [show X^3*P=X*(X^2*P) by ring,coeff_X_shift]
  have h : (X^2*P).coeff=shift (shift P.coeff) := funext (coeff_X2_shift P)
  rw [h]

theorem weighted_recurrence (q p i : ℕ) :
    ((i:ℤ)+1)*(weighted q p).coeff (i+1)=
      ((q:ℤ)+2*(p:ℤ)-3*(i:ℤ))*(weighted q p).coeff i+
      (2*((q:ℤ)+(p:ℤ))-2*((i:ℤ)-1))*shift (weighted q p).coeff i := by
  let P := weighted q p
  have h := congrArg (fun Q : Polynomial ℤ => Q.coeff i) (weighted_diff_identity q p)
  dsimp only at h
  change ((1+3*X+2*X^2)*derivative P).coeff i=
    ((C ((q:ℤ)+2*(p:ℤ))+C (2*((q:ℤ)+(p:ℤ)))*X)*P).coeff i at h
  rw [show (1+3*X+2*X^2)*derivative P =
      derivative P+C 3*(X*derivative P)+C 2*(X^2*derivative P) by norm_num; ring,
    show (C ((q:ℤ)+2*(p:ℤ))+C (2*((q:ℤ)+(p:ℤ)))*X)*P =
      C ((q:ℤ)+2*(p:ℤ))*P+C (2*((q:ℤ)+(p:ℤ)))*(X*P) by ring] at h
  simp only [coeff_add,coeff_C_mul,coeff_X_shift,coeff_X2_shift,coeff_derivative,Nat.cast_succ] at h
  change ((i:ℤ)+1)*P.coeff (i+1)=_
  cases i with
  | zero =>
    simp [shift] at h ⊢
    linarith only [h]
  | succ i =>
    cases i with
    | zero =>
      simp [shift,coeff_derivative] at h ⊢
      linarith only [h]
    | succ i =>
      simp only [shift,coeff_derivative,Nat.cast_succ] at h ⊢
      nlinarith only [h]

theorem switched_recurrence (b c i : ℕ) :
    ((i:ℤ)+1)*(switched b c).coeff (i+1)=
      (2*(b:ℤ)+3*(c:ℤ)-5*(i:ℤ))*(switched b c).coeff i+
      (6*(b:ℤ)+8*(c:ℤ)-7*((i:ℤ)-1))*shift (switched b c).coeff i+
      (2*(b:ℤ)+4*(c:ℤ)-2*((i:ℤ)-2))*shift (shift (switched b c).coeff) i := by
  let P := switched b c
  have h := congrArg (fun Q : Polynomial ℤ => Q.coeff i) (switched_diff_identity b c)
  dsimp only at h
  change ((1+5*X+7*X^2+2*X^3)*derivative P).coeff i=
    ((C (2*(b:ℤ)+3*(c:ℤ))+C (6*(b:ℤ)+8*(c:ℤ))*X+C (2*(b:ℤ)+4*(c:ℤ))*X^2)*P).coeff i at h
  rw [show (1+5*X+7*X^2+2*X^3)*derivative P=
      derivative P+C 5*(X*derivative P)+C 7*(X^2*derivative P)+C 2*(X^3*derivative P) by norm_num; ring,
    show (C (2*(b:ℤ)+3*(c:ℤ))+C (6*(b:ℤ)+8*(c:ℤ))*X+C (2*(b:ℤ)+4*(c:ℤ))*X^2)*P =
      C (2*(b:ℤ)+3*(c:ℤ))*P+C (6*(b:ℤ)+8*(c:ℤ))*(X*P)+C (2*(b:ℤ)+4*(c:ℤ))*(X^2*P) by ring] at h
  simp only [coeff_add,coeff_C_mul,coeff_X_shift,coeff_X2_shift,coeff_X3_shift,coeff_derivative,Nat.cast_succ] at h
  change ((i:ℤ)+1)*P.coeff (i+1)=_
  cases i with
  | zero =>
    simp [shift] at h ⊢
    linarith only [h]
  | succ i =>
    cases i with
    | zero =>
      simp [shift,coeff_derivative] at h ⊢
      linarith only [h]
    | succ i =>
      cases i with
      | zero =>
        simp [shift,coeff_derivative] at h ⊢
        linarith only [h]
      | succ i =>
        simp only [shift,coeff_derivative,Nat.cast_succ] at h ⊢
        nlinarith only [h]

namespace Exact

/-- Three-state linear generator. The output has no repeated
polynomial multiplications and stores exactly the required ranks. -/
def recCoeffs (next : ℕ→ℤ→ℤ→ℤ→ℤ) : ℕ→ℕ→ℤ→ℤ→ℤ→List ℤ
  | 0,_,_,_,_ => []
  | n+1,i,x,y,z => x::recCoeffs next n (i+1) (next i x y z) x y

@[simp] theorem length_recCoeffs (next : ℕ→ℤ→ℤ→ℤ→ℤ)
    (n i : ℕ) (x y z : ℤ) : (recCoeffs next n i x y z).length=n := by
  induction n generalizing i x y z with
  | zero => rfl
  | succ n ih => simp [recCoeffs,ih]

theorem recCoeffs_correct {next : ℕ→ℤ→ℤ→ℤ→ℤ} {f : ℕ→ℤ}
    (h : ∀ i, next i (f i) (shift f i) (shift (shift f) i)=f (i+1))
    (n i j : ℕ) (hj : j < n) :
    get (recCoeffs next n i (f i) (shift f i) (shift (shift f) i)) j=f (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [recCoeffs]
    | succ j =>
      simp only [recCoeffs,get_cons_succ,h]
      have hh := ih (i+1) j (by omega)
      simpa [shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def nextRef (q p i : ℕ) (x y _z : ℤ) : ℤ :=
  (((q:ℤ)+2*(p:ℤ)-3*(i:ℤ))*x+(2*((q:ℤ)+(p:ℤ))-2*((i:ℤ)-1))*y)/((i:ℤ)+1)

def nextSwitch (b c i : ℕ) (x y z : ℤ) : ℤ :=
  ((2*(b:ℤ)+3*(c:ℤ)-5*(i:ℤ))*x+
   (6*(b:ℤ)+8*(c:ℤ)-7*((i:ℤ)-1))*y+
   (2*(b:ℤ)+4*(c:ℤ)-2*((i:ℤ)-2))*z)/((i:ℤ)+1)

theorem nextRef_correct (q p i : ℕ) :
    nextRef q p i ((weighted q p).coeff i) (shift (weighted q p).coeff i)
      (shift (shift (weighted q p).coeff) i)=(weighted q p).coeff (i+1) := by
  unfold nextRef
  exact Int.ediv_eq_of_eq_mul_right (by omega) (weighted_recurrence q p i).symm

theorem nextSwitch_correct (b c i : ℕ) :
    nextSwitch b c i ((switched b c).coeff i) (shift (switched b c).coeff i)
      (shift (shift (switched b c).coeff) i)=(switched b c).coeff (i+1) := by
  unfold nextSwitch
  exact Int.ediv_eq_of_eq_mul_right (by omega) (switched_recurrence b c i).symm

def weightedLinear (q p : ℕ) : List ℤ := recCoeffs (nextRef q p) (q+p+1) 0 1 0 0
def switchedLinear (b c : ℕ) : List ℤ := recCoeffs (nextSwitch b c) (b+2*c+1) 0 1 0 0

theorem weightedLinear_represents (q p : ℕ) : Represents (weightedLinear q p) (weighted q p) := by
  intro i
  by_cases hi : i < q+p+1
  · have h := recCoeffs_correct (nextRef_correct q p) (q+p+1) 0 i hi
    have h₀ : (weighted q p).coeff 0=1 := by simp [weighted,low,high,coeff_zero_eq_eval_zero]
    simpa [weightedLinear,shift,h₀] using h
  · have hz := rankBounds_zero_above (weighted_rankBounds q p) (i:=i) (by omega)
    have hlen : (weightedLinear q p).length ≤ i := by simp [weightedLinear]; omega
    rw [at_zero_of_ge hlen,hz]

theorem switchedLinear_represents (b c : ℕ) : Represents (switchedLinear b c) (switched b c) := by
  intro i
  by_cases hi : i < b+2*c+1
  · have h := recCoeffs_correct (nextSwitch_correct b c) (b+2*c+1) 0 i hi
    have h₀ : (switched b c).coeff 0=1 := by simp [switched,high,paired,coeff_zero_eq_eval_zero]
    simpa [switchedLinear,shift,h₀] using h
  · have hz := switched_zero_above b c i (by omega)
    have hlen : (switchedLinear b c).length ≤ i := by simp [switchedLinear]; omega
    rw [at_zero_of_ge hlen,hz]

theorem weightedLinear_eq (a b c : ℕ) :
    weightedLinear (a+c) (b+c)=refCoeffs a b c := by
  apply list_eq_of_represents (weightedLinear_represents (a+c) (b+c))
    (by simpa [weighted,low,high] using represents_ref a b c)
  simp [weightedLinear]
  omega

theorem switchedLinear_eq (b c : ℕ) : switchedLinear b c=relaxedCoeffs b c :=
  list_eq_of_represents (switchedLinear_represents b c)
    (by simpa [switched,high,paired] using represents_relaxed b c)
    (by simp [switchedLinear]; omega)

theorem lowLinear_eq (c : ℕ) : weightedLinear c 0=powMul1 1 c [1] := by
  apply list_eq_of_represents (weightedLinear_represents c 0)
    (by simpa [weighted,low,high] using represents_powMul1 represents_one 1 c)
  simp [weightedLinear]
  omega

def uncorrectedLinear (a b c : ℕ) : List ℤ :=
  combineRelaxed (weightedLinear (a+c) (b+c)) (switchedLinear b c)

def spiderLinear (a b c : ℕ) : List ℤ :=
  if a=0 then zipPad (·-·) (uncorrectedLinear a b c) (sh (sh (weightedLinear c 0) (b+c)) 1)
  else uncorrectedLinear a b c

theorem uncorrectedLinear_eq (a b c : ℕ) : uncorrectedLinear a b c=uncorrectedCoeffs a b c := by
  unfold uncorrectedLinear
  rw [weightedLinear_eq a b c,switchedLinear_eq]
  rfl

theorem spiderLinear_eq (a b c : ℕ) : spiderLinear a b c=spiderCoeffs a b c := by
  unfold spiderLinear spiderCoeffs
  rw [uncorrectedLinear_eq,lowLinear_eq]
  rfl

def linearBaseCase (a c : ℕ) : Bool :=
  let f := uncorrectedLinear a 0 c
  lcScan f &&
  lrPairFast f (uncorrectedLinear (a+1) 0 c) false &&
  (if a>0 then lrPairFast f (uncorrectedLinear (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairFast (uncorrectedLinear a 1 c) (uncorrectedLinear a 0 (c+1)) false

theorem linearBaseCase_eq (a c : ℕ) : linearBaseCase a c=baseCaseFast a c := by
  unfold linearBaseCase
  simp only [uncorrectedLinear_eq]
  rfl

def linearCorrectionCase (b c : ℕ) : Bool :=
  correctedPairFast (spiderLinear 0 b c) (spiderLinear 1 b c) &&
  correctedPairFast (spiderLinear 1 b c) (spiderLinear 0 (b+1) c) &&
  (if b>0 then correctedPairFast (spiderLinear 0 b c) (spiderLinear 0 (b-1) (c+1))
    else true)

theorem linearCorrectionCase_eq (b c : ℕ) : linearCorrectionCase b c=correctionCaseFast b c := by
  unfold linearCorrectionCase
  simp only [spiderLinear_eq]
  rfl

def linearRow (bound c : ℕ) : Bool :=
  (List.range (bound-c)).all (fun a=>linearBaseCase a c) &&
  (List.range (c+5)).all (fun b=>linearCorrectionCase b c)

theorem linearRow_eq (bound c : ℕ) : linearRow bound c=rowFast bound c := by
  unfold linearRow rowFast
  simp only [linearBaseCase_eq,linearCorrectionCase_eq]

def linearBridge (bound : ℕ) : Bool := (List.range bound).all (linearRow bound)

theorem linearBridge_eq (bound : ℕ) : linearBridge bound=bridgeFast bound := by
  unfold linearBridge bridgeFast
  rw [show linearRow bound=rowFast bound from funext (linearRow_eq bound)]

end Exact
end ShortSpider
