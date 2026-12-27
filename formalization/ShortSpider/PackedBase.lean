import ShortSpider.PackedFast
import ShortSpider.LinearRecurrence

namespace ShortSpider.Packed
open Polynomial

def decode (w : ℕ) : ℕ→ℕ→List ℤ
  | 0,_ => []
  | n+1,x => (x % (2^w) : ℕ)::decode w n (x >>> w)

@[simp] theorem decode_length (w n x : ℕ) : (decode w n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [decode,ih]

theorem decode_pack_get (w n k : ℕ) (f : ℕ→ℕ) (hf : ∀ i < n, f i<2^w) (hk : k<n) :
    Exact.get (decode w n (pack (2^w) n f)) k=(f k:ℤ) := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [decode,Exact.get_cons_zero,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ k =>
      simp only [decode,Exact.get_cons_succ,Nat.shiftRight_eq_div_pow]
      rw [pack_div _ _ _ (by positivity) (hf 0 (by omega))]
      exact ih k (fun i=>f (i+1)) (fun i hi=>hf (i+1) (by omega)) (by omega)

def packedUncorrected (a b c B : ℕ) : ℕ :=
  (1+B)^(a+c)*(1+2*B)^(b+c)+B*(1+2*B)^b*(1+3*B+B^2)^c

def uncLength (a b c : ℕ) : ℕ := max (1+a+b+2*c) (2+b+2*c)

theorem uncorrected_repr (a b c : ℕ) : Exact.Represents (Exact.uncorrectedCoeffs a b c) (uncorrected a b c) := by
  simpa [uncorrected,reference,switched,low,high,paired] using Exact.represents_uncorrected a b c

theorem uncorrected_degree_bound (a b c : ℕ) :
    (uncorrected a b c).natDegree < uncLength a b c := by
  have hpos : 0<uncLength a b c := by unfold uncLength; omega
  rw [show uncLength a b c=uncLength a b c-1+1 by omega,Nat.lt_succ_iff,
    natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← uncorrected_repr a b c i,Exact.at_zero_of_ge]
  simpa [uncLength] using (show uncLength a b c ≤ i by omega)

theorem packedUncorrected_eq (a b c B : ℕ) :
    packedUncorrected a b c B = pack B (uncLength a b c) (fun i=>(uncorrected a b c).coeff i |>.toNat) := by
  let P := uncorrected a b c
  let n := uncLength a b c
  have hdeg : P.natDegree < n := uncorrected_degree_bound a b c
  have he : P.eval (B:ℤ) = (pack B n (fun i=>(P.coeff i).toNat):ℤ) := by
    rw [eval_eq_sum_range' hdeg,pack_eq_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [Int.toNat_of_nonneg (uncorrected_nonneg a b c i)]
  have hev : P.eval (B:ℤ)=(packedUncorrected a b c B:ℤ) := by
    unfold P uncorrected reference switched low high paired packedUncorrected
    push_cast
    simp
    ring
  rw [hev] at he
  exact_mod_cast he

theorem uncorrected_coeff_bound (a b c i : ℕ) :
    ((uncorrected a b c).coeff i).toNat ≤ 2^(2*(a+b+2*c)+1) := by
  let P := uncorrected a b c
  let n := uncLength a b c
  let m := a+b+2*c
  have hdeg : P.natDegree < n := uncorrected_degree_bound a b c
  by_cases hi : i < n
  · have hsum : P.coeff i ≤ P.eval 1 := by
      rw [eval_eq_sum_range' hdeg]
      simp only [one_pow,mul_one]
      apply Finset.single_le_sum
      · intro j hj
        exact uncorrected_nonneg a b c j
      · exact Finset.mem_range.mpr hi
    have hr : (2:ℤ)^(a+c)*3^(b+c) ≤ 4^m := by
      have h1 : (2:ℤ)^(a+c)≤4^(a+c) := by gcongr <;> norm_num
      have h2 : (3:ℤ)^(b+c)≤4^(b+c) := by gcongr <;> norm_num
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    have hs : (3:ℤ)^b*5^c ≤ 4^m := by
      have h1 : (3:ℤ)^b≤4^b := by gcongr <;> norm_num
      have h2 : (5:ℤ)^c≤16^c := by gcongr <;> norm_num
      have hh := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc
        _ ≤ _ := hh
        _ = (4:ℤ)^(b+2*c) := by rw [pow_add,pow_mul]; norm_num
        _ ≤ 4^m := by exact pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
    have hev : P.eval 1=(2:ℤ)^(a+c)*3^(b+c)+3^b*5^c := by norm_num [P,uncorrected,reference,switched,low,high,paired]
    have hp : P.coeff i ≤ (2:ℤ)^(2*m+1) := by
      rw [hev] at hsum
      have he : (2:ℤ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; norm_num; ring
      rw [he]
      linarith only [hsum,hr,hs]
    change (P.coeff i).toNat ≤ 2^(2*m+1)
    exact (Int.toNat_le_toNat hp).trans_eq (by norm_cast)
  · have hz : P.coeff i=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [P] at hz
    simp [hz]

def decodedCoeffs (a b c : ℕ) : List ℤ :=
  let m := a+b+2*c
  let w := 2*m+3
  decode w (uncLength a b c) (packedUncorrected a b c (2^w))

theorem decodedCoeffs_eq (a b c : ℕ) :
    decodedCoeffs a b c=Exact.uncorrectedLinear a b c := by
  rw [Exact.uncorrectedLinear_eq]
  let P := uncorrected a b c
  let n := uncLength a b c
  let w := 2*(a+b+2*c)+3
  refine Exact.list_eq_of_represents (P:=P) ?_ (uncorrected_repr a b c) ?_
  · intro i
    by_cases hi : i < n
    · change Exact.get (decode w n (packedUncorrected a b c (2^w))) i = P.coeff i
      rw [packedUncorrected_eq,decode_pack_get w n i (fun j=>(P.coeff j).toNat)
        (fun j hj=> (uncorrected_coeff_bound a b c j).trans_lt
          (pow_lt_pow_right₀ (by norm_num) (by dsimp [w]; omega))) hi]
      exact Int.toNat_of_nonneg (uncorrected_nonneg a b c i)
    · rw [Exact.at_zero_of_ge,← uncorrected_repr a b c i,Exact.at_zero_of_ge]
      · simpa only [Exact.length_uncorrectedCoeffs] using (show n ≤ i by omega)
      · simp [decodedCoeffs,uncLength]
        unfold n uncLength at hi
        omega
  · simp [decodedCoeffs,uncLength]

def decodedBaseCase (a c : ℕ) : Bool :=
  let f := decodedCoeffs a 0 c
  Exact.lcScan f &&
  Exact.lrPairFast f (decodedCoeffs (a+1) 0 c) false &&
  (if a>0 then Exact.lrPairFast f (decodedCoeffs (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  Exact.lrPairFast (decodedCoeffs a 1 c) (decodedCoeffs a 0 (c+1)) false

theorem decodedBaseCase_eq (a c : ℕ) : decodedBaseCase a c=Exact.linearBaseCase a c := by
  simp only [decodedBaseCase,decodedCoeffs_eq,Exact.linearBaseCase]

def decodedBaseRow (c cut : ℕ) : Bool := (List.range cut).all (fun a=>decodedBaseCase a c)

theorem decodedBaseRow_eq (c cut : ℕ) : decodedBaseRow c cut=(List.range cut).all (fun a=>Exact.linearBaseCase a c) := by
  simp only [decodedBaseRow,decodedBaseCase_eq]

def decodedBaseChunk (c start count : ℕ) : Bool :=
  (List.range count).all (fun i=>decodedBaseCase (start+i) c)

theorem decodedBaseChunk_sound (c start count : ℕ) (h : decodedBaseChunk c start count=true)
    (i : ℕ) (hi : i<count) : Exact.linearBaseCase (start+i) c=true := by
  unfold decodedBaseChunk at h
  simpa only [decodedBaseCase_eq] using List.all_eq_true.mp h i (List.mem_range.mpr hi)

end ShortSpider.Packed
