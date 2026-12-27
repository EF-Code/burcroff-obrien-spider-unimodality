import ShortSpider.PackedModeCheck
import ShortSpider.RankOrder

namespace ShortSpider.Packed
open Polynomial

theorem pack_eq_sum (B n : ℕ) (f : ℕ→ℕ) :
    pack B n f=∑ i ∈ Finset.range n, f i*B^i := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ']
    simp only [pow_zero,mul_one,pow_succ,Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem actual_coeff_nonneg_local (a b c i : ℕ) : 0 ≤ (omissionPoly a b c).coeff i := by
  cases i with
  | zero => rw [omission_coeff_zero]; exact (reference_rankBounds a b c).1 0
  | succ i => rw [omission_coeff_succ]; exact add_nonneg ((reference_rankBounds a b c).1 _) (successful_bounded a b c i).1

theorem actual_zero_above (a b c i : ℕ) (hi : a+b+2*c+1 < i) :
    (omissionPoly a b c).coeff i=0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [omission_coeff_succ,rankBounds_zero_above (reference_rankBounds a b c) (by omega)]
    obtain ⟨hlo,hhi⟩ := successful_bounded a b c i
    rw [rankBounds_zero_above (reference_rankBounds a b c) (by omega)] at hhi
    exact zero_add _ |>.trans (le_antisymm hhi hlo)

theorem actual_coeff_bound (a b c i : ℕ) :
    ((omissionPoly a b c).coeff i).toNat≤2^(order a b c) := by
  by_cases hi : i≤order a b c
  · rw [coeff_omissionPoly a b c i hi,Int.toNat_natCast]
    classical
    unfold ShortSpider_coeff
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_powerset,Finset.card_univ,Fintype.card_fin]
    rfl
  · have hz : a+b+2*c+1 < i := by unfold order at hi; omega
    rw [actual_zero_above a b c i hz,Int.toNat_zero]
    exact Nat.zero_le _

def packedSpider (a b c B : ℕ) : ℕ :=
  (1+B)^(a+c)*(1+2*B)^(b+c)+B*(1+2*B)^b*(1+3*B+B^2)^c -
    if a=0 then B^(b+c+1)*(1+B)^c else 0

theorem packedSpider_eq (a b c B : ℕ) :
    packedSpider a b c B = pack B (a+b+2*c+2) (fun i=>(omissionPoly a b c).coeff i |>.toNat) := by
  let P := omissionPoly a b c
  let n := a+b+2*c+2
  have hdeg : P.natDegree < n := by
    have hh : P.natDegree ≤ a+b+2*c+1 := natDegree_le_iff_coeff_eq_zero.mpr
      (fun i hi=>actual_zero_above a b c i hi)
    omega
  have he : P.eval (B:ℤ) = (pack B n (fun i=>(P.coeff i).toNat):ℤ) := by
    rw [eval_eq_sum_range' hdeg,pack_eq_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [Int.toNat_of_nonneg (actual_coeff_nonneg_local a b c i)]
  have hev : P.eval (B:ℤ) =
      ((1+(B:ℤ))^(a+c)*(1+2*(B:ℤ))^(b+c)+(B:ℤ)*(1+2*(B:ℤ))^b*(1+3*(B:ℤ)+(B:ℤ)^2)^c -
        if a=0 then (B:ℤ)^(b+c+1)*(1+(B:ℤ))^c else 0) := by
    unfold P
    rw [omissionPoly_eq_reference]
    unfold reference successful switched correction low high paired
    by_cases ha : a=0
    · simp [ha,pow_succ]
      ring
    · simp [ha]
      ring
  have hnon : 0≤P.eval (B:ℤ) := by rw [he]; positivity
  unfold packedSpider
  zify
  rw [Int.ofNat_sub (by
    by_cases ha : a=0
    · simp [ha] at hnon hev ⊢
      push_cast
      nlinarith only [hnon,hev]
    · simp [ha])]
  push_cast
  split <;> simp_all [P,n]

def spiderModeCheck (a b c k : ℕ) : Bool :=
  let m := a+b+2*c
  let w := 2*m+3
  checkMode w (m+2) (packedSpider a b c (2^w)) k

theorem spiderModeCheck_sound (a b c k : ℕ) (h : spiderModeCheck a b c k=true) :
    HasMode (omissionPoly a b c).coeff k ∧ FirstMode (omissionPoly a b c).coeff k ∧
      0<(omissionPoly a b c).coeff k := by
  let f := fun i=>(omissionPoly a b c).coeff i |>.toNat
  let m := a+b+2*c
  let w := 2*m+3
  have hf : ∀ i, f i < 2^(w-1) := by
    intro i
    have hh := actual_coeff_bound a b c i
    have he : order a b c < w-1 := by unfold order w m; omega
    exact hh.trans_lt (pow_lt_pow_right₀ (by norm_num) he)
  have hz : ∀ i≥m+2,f i=0 := by
    intro i hi
    simp [f,actual_zero_above a b c i (by dsimp [m] at hi; omega)]
  have he : (fun i=>(f i:ℤ))=(omissionPoly a b c).coeff := by
    funext i
    exact Int.toNat_of_nonneg (actual_coeff_nonneg_local a b c i)
  obtain ⟨hm,hfm,hpos⟩ := checkMode_sound w (m+2) (packedSpider a b c (2^w)) k f
    (by dsimp [w]; omega) hf hz (packedSpider_eq a b c _) h
  rw [he] at hm hfm
  have hp : (0:ℤ)<(f k:ℤ) := by exact_mod_cast hpos
  change 0<(fun i=>(f i:ℤ)) k at hp
  rw [he] at hp
  exact ⟨hm,hfm,hp⟩

end ShortSpider.Packed
