import ShortSpider.Modes

namespace ShortSpider.Exact

open Polynomial
open scoped BigOperators

/-- Coefficients in increasing order, extended by zero beyond the list. -/
def get (p : List ℤ) (k : ℕ) : ℤ := p.getD k 0

def Represents (p : List ℤ) (P : Polynomial ℤ) : Prop :=
  ∀ k, get p k = P.coeff k

theorem at_zero_of_ge {p : List ℤ} {k : ℕ} (h : p.length ≤ k) : get p k = 0 := by
  simp [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

def pad (p : List ℤ) (n : ℕ) : List ℤ := p ++ List.replicate n 0

def sh (p : List ℤ) (n : ℕ) : List ℤ := List.replicate n 0 ++ p

@[simp] theorem length_pad (p : List ℤ) (n : ℕ) : (pad p n).length = p.length+n := by
  simp [pad]

@[simp] theorem length_sh (p : List ℤ) (n : ℕ) : (sh p n).length = n+p.length := by
  simp [sh]

@[simp] theorem at_pad (p : List ℤ) (n k : ℕ) : get (pad p n) k = get p k := by
  unfold get pad
  rw [List.getD_eq_getElem?_getD,List.getElem?_append,List.getD_eq_getElem?_getD]
  split
  · rfl
  · next h =>
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp only [Option.getD_none]
    simp [List.getElem?_replicate]
    split <;> rfl

theorem at_sh (p : List ℤ) (n k : ℕ) : get (sh p n) k = if n ≤ k then get p (k-n) else 0 := by
  unfold get sh
  rw [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_replicate]
  split
  · next h =>
    simp [List.getElem?_replicate,h,show ¬ n ≤ k by omega]
  · next h =>
    simp [show n ≤ k by omega,List.getD_eq_getElem?_getD]

/-- Equal-length zip is exact coefficientwise when the padded zero pair maps
to zero; the explicit length condition avoids any truncation assumption. -/
theorem at_zipWith {p q : List ℤ} {f : ℤ → ℤ → ℤ}
    (hlen : p.length=q.length) (hf : f 0 0=0) (k : ℕ) :
    get (List.zipWith f p q) k = f (get p k) (get q k) := by
  by_cases hk : k < p.length
  · have hkq : k < q.length := by omega
    simp only [get,List.getD_eq_getElem?_getD,List.getElem?_zipWith,
      List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hkq,Option.getD_some]
  · have hkp : p.length ≤ k := by omega
    have hkq : q.length ≤ k := by omega
    rw [at_zero_of_ge hkp,at_zero_of_ge hkq,hf]
    apply at_zero_of_ge
    simp [List.length_zipWith,hlen,hkq]

def mul1 (w : ℤ) (p : List ℤ) : List ℤ :=
  List.zipWith (fun x y => x+w*y) (pad p 1) (sh p 1)

def mul2 (u v : ℤ) (p : List ℤ) : List ℤ :=
  List.zipWith (fun x y => x+v*y)
    (List.zipWith (fun x y => x+u*y) (pad p 2) (pad (sh p 1) 1))
    (sh p 2)

theorem at_mul1 (w : ℤ) (p : List ℤ) (k : ℕ) :
    get (mul1 w p) k = get p k + w*(if 1≤k then get p (k-1) else 0) := by
  unfold mul1
  rw [at_zipWith (by simp only [length_pad,length_sh]; omega) (by ring),at_pad,at_sh]

theorem at_mul2 (u v : ℤ) (p : List ℤ) (k : ℕ) :
    get (mul2 u v p) k =
      get p k + u*(if 1≤k then get p (k-1) else 0) +
        v*(if 2≤k then get p (k-2) else 0) := by
  unfold mul2
  rw [at_zipWith (by simp only [List.length_zipWith,length_pad,length_sh]; omega) (by ring)]
  rw [at_zipWith (by simp only [length_pad,length_sh]; omega) (by ring)]
  rw [at_pad,at_pad,at_sh,at_sh]

theorem represents_one : Represents [1] (1 : Polynomial ℤ) := by
  intro k
  cases k <;> simp [get,List.getD_eq_getElem?_getD,Polynomial.coeff_one]

theorem represents_mul1 {p : List ℤ} {P : Polynomial ℤ}
    (h : Represents p P) (w : ℤ) : Represents (mul1 w p) (P*(1+C w*X)) := by
  intro k
  rw [at_mul1,h]
  have he : P*(1+C w*X) = P + C w*(P*X^1) := by ring
  rw [he,coeff_add,coeff_C_mul,coeff_mul_X_pow']
  change ∀ k, get p k = P.coeff k at h
  simp only [h]

theorem represents_mul2 {p : List ℤ} {P : Polynomial ℤ}
    (h : Represents p P) (u v : ℤ) :
    Represents (mul2 u v p) (P*(1+C u*X+C v*X^2)) := by
  intro k
  rw [at_mul2,h]
  have he : P*(1+C u*X+C v*X^2) = P+C u*(P*X^1)+C v*(P*X^2) := by ring
  rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X_pow']
  change ∀ k, get p k = P.coeff k at h
  simp only [h]

def powMul1 (w : ℤ) : ℕ → List ℤ → List ℤ
  | 0,p => p
  | n+1,p => mul1 w (powMul1 w n p)

def powMul2 (u v : ℤ) : ℕ → List ℤ → List ℤ
  | 0,p => p
  | n+1,p => mul2 u v (powMul2 u v n p)

theorem represents_powMul1 {p : List ℤ} {P : Polynomial ℤ}
    (h : Represents p P) (w : ℤ) (n : ℕ) :
    Represents (powMul1 w n p) (P*(1+C w*X)^n) := by
  induction n with
  | zero => simpa [powMul1] using h
  | succ n ih =>
    rw [powMul1,pow_succ,← mul_assoc]
    exact represents_mul1 ih w

theorem represents_powMul2 {p : List ℤ} {P : Polynomial ℤ}
    (h : Represents p P) (u v : ℤ) (n : ℕ) :
    Represents (powMul2 u v n p) (P*(1+C u*X+C v*X^2)^n) := by
  induction n with
  | zero => simpa [powMul2] using h
  | succ n ih =>
    rw [powMul2,pow_succ,← mul_assoc]
    exact represents_mul2 ih u v

def zipPad (f : ℤ → ℤ → ℤ) (p q : List ℤ) : List ℤ :=
  List.zipWith f (pad p (q.length-p.length)) (pad q (p.length-q.length))

theorem at_zipPad (f : ℤ → ℤ → ℤ) (p q : List ℤ) (hf : f 0 0=0) (k : ℕ) :
    get (zipPad f p q) k = f (get p k) (get q k) := by
  unfold zipPad
  rw [at_zipWith (by simp only [length_pad]; omega) hf,at_pad,at_pad]

theorem represents_zipAdd {p q : List ℤ} {P Q : Polynomial ℤ}
    (hp : Represents p P) (hq : Represents q Q) :
    Represents (zipPad (·+·) p q) (P+Q) := by
  intro k
  rw [at_zipPad _ _ _ (by simp),hp,hq,coeff_add]

theorem represents_zipSub {p q : List ℤ} {P Q : Polynomial ℤ}
    (hp : Represents p P) (hq : Represents q Q) :
    Represents (zipPad (·-·) p q) (P-Q) := by
  intro k
  rw [at_zipPad _ _ _ (by simp),hp,hq,coeff_sub]

theorem represents_sh {p : List ℤ} {P : Polynomial ℤ}
    (h : Represents p P) (n : ℕ) :
    Represents (sh p n) (X^n*P) := by
  intro k
  rw [at_sh,coeff_X_pow_mul']
  change ∀ k, get p k = P.coeff k at h
  simp only [h]

def refCoeffs (a b c : ℕ) : List ℤ :=
  powMul1 2 (b+c) (powMul1 1 (a+c) [1])

def relaxedCoeffs (b c : ℕ) : List ℤ :=
  powMul2 3 1 c (powMul1 2 b [1])

def correctionCoeffs (b c : ℕ) : List ℤ :=
  sh (powMul1 1 c [1]) (b+c)

def uncorrectedCoeffs (a b c : ℕ) : List ℤ :=
  zipPad (·+·) (refCoeffs a b c) (sh (relaxedCoeffs b c) 1)

def spiderCoeffs (a b c : ℕ) : List ℤ :=
  if a=0 then zipPad (·-·) (uncorrectedCoeffs a b c) (sh (correctionCoeffs b c) 1)
  else uncorrectedCoeffs a b c

theorem represents_ref (a b c : ℕ) :
    Represents (refCoeffs a b c) ((1+X)^(a+c)*(1+2*X)^(b+c)) := by
  unfold refCoeffs
  simpa using represents_powMul1 (represents_powMul1 represents_one 1 (a+c)) 2 (b+c)

theorem represents_relaxed (b c : ℕ) :
    Represents (relaxedCoeffs b c) ((1+2*X)^b*(1+3*X+X^2)^c) := by
  unfold relaxedCoeffs
  simpa using represents_powMul2 (represents_powMul1 represents_one 2 b) 3 1 c

theorem represents_correction (b c : ℕ) :
    Represents (correctionCoeffs b c) (X^(b+c)*(1+X)^c) := by
  unfold correctionCoeffs
  simpa using represents_sh (represents_powMul1 represents_one 1 c) (b+c)

theorem represents_uncorrected (a b c : ℕ) :
    Represents (uncorrectedCoeffs a b c)
      ((1+X)^(a+c)*(1+2*X)^(b+c) + X*((1+2*X)^b*(1+3*X+X^2)^c)) := by
  unfold uncorrectedCoeffs
  simpa using represents_zipAdd (represents_ref a b c) (represents_sh (represents_relaxed b c) 1)

theorem represents_spider (a b c : ℕ) :
    Represents (spiderCoeffs a b c) (omissionPoly a b c) := by
  unfold spiderCoeffs
  rw [omissionPoly_formula]
  by_cases ha : a=0
  · rw [if_pos ha,if_pos ha]
    have h := represents_zipSub (represents_uncorrected a b c)
      (represents_sh (represents_correction b c) 1)
    have he :
      ((1+X)^(a+c)*(1+2*X)^(b+c) + X*((1+2*X)^b*(1+3*X+X^2)^c) -
        X^1*(X^(b+c)*(1+X)^c) : Polynomial ℤ) =
      ((1+X)^(a+c)*(1+2*X)^(b+c) + X*((1+2*X)^b*(1+3*X+X^2)^c -
        X^(b+c)*(1+X)^c) : Polynomial ℤ) := by ring
    rwa [he] at h
  · simpa only [if_neg ha,sub_zero] using represents_uncorrected a b c

/-- Executable exact integer coefficient agrees with the actual dominating
set count, for all input parameters. -/
theorem at_spider_eq_actual (a b c k : ℕ) (hk : k≤order a b c) :
    get (spiderCoeffs a b c) k = (ShortSpider_coeff a b c (order a b c-k) : ℤ) := by
  rw [represents_spider a b c k,coeff_omissionPoly a b c k hk]

end ShortSpider.Exact
