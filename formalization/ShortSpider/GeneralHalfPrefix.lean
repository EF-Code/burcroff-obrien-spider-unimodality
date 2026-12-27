import ShortSpider.StrongMask

namespace ShortSpider
open Polynomial
open scoped BigOperators

/-- A symmetric sequence increasing strictly up to its midpoint is
strictly ordered on each reflected left pair with sum     <     degree. -/
theorem symmetric_left_strict {f : ℕ→ℤ} {d : ℕ}
    (hsym : ∀ i    ≤    d, f i=f (d-i))
    (hinc : ∀ i, 2*(i+1)    ≤    d → f i    <    f (i+1))
    {i j : ℕ} (hij : i    <    j) (hleft : i+j    <    d) : f i    <    f j := by
  let t := min j (d-j)
  have hit : i    <    t := by dsimp [t]; omega
  have ht : t    ≤    d/2 := by dsimp [t]; omega
  have hsame : f j=f t := by
    unfold t
    by_cases h : j    ≤    d-j
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      exact hsym j (by omega)
  rw [hsame]
  have h₁ := hinc i (by omega)
  have h₂ : f (i+1)    ≤    f t := increasingChain (m:=d/2)
    (fun k hk => (hinc k (by omega)).le) (by omega) ht
  exact h₁.trans_le h₂

theorem symmetric_left_weak {f : ℕ→ℤ} {d : ℕ}
    (hsym : ∀ i    ≤    d, f i=f (d-i))
    (hinc : ∀ i, 2*(i+1)    ≤    d → f i    ≤    f (i+1))
    {i j : ℕ} (hij : i    ≤    j) (hleft : i+j    ≤    d) : f i    ≤    f j := by
  let t := min j (d-j)
  have hit : i    ≤    t := by dsimp [t]; omega
  have ht : t    ≤    d/2 := by dsimp [t]; omega
  have hsame : f j=f t := by
    unfold t
    by_cases h : j    ≤    d-j
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      exact hsym j (by omega)
  rw [hsame]
  exact increasingChain (m:=d/2) (fun k hk => hinc k (by omega)) hit ht

theorem symmetricProduct_strict_prefix (b c k : ℕ) (hk : 2*(k+1)    ≤    b+2*c) :
    (symmetricProduct b c).coeff k    <    (symmetricProduct b c).coeff (k+1) := by
  induction b generalizing k with
  | zero =>
    induction c generalizing k with
    | zero => omega
    | succ c ih =>
      have he : symmetricProduct 0 (c+1)=symmetricProduct 0 c*paired := by
        unfold symmetricProduct
        rw [pow_succ,mul_assoc]
      rw [he,show paired=1+C 3*X+C 1*X^2 by unfold paired; norm_num,quadConv_coeff]
      let P := symmetricProduct 0 c
      have hnon := (symmetricProduct_noHoles 0 c).1
      have hsym := symmetricProduct_symm 0 c
      have hweak := symmetricProduct_prefix 0 c
      have hpos0 := symmetricProduct_positive 0 c 0 (by omega)
      cases k with
      | zero =>
        simp [quadConv,shift]
        linarith [hnon 1,hpos0]
      | succ k =>
        cases k with
        | zero =>
          simp [quadConv,shift]
          have hdiff := ih 0 (by omega)
          linarith [hnon 2,hdiff]
        | succ k =>
          simp only [quadConv,shift]
          have hdiff := ih (k+1) (by omega)
          have hleft := symmetric_left_weak hsym hweak
            (i:=k) (j:=k+1+1+1) (by omega) (by omega)
          nlinarith only [hdiff,hleft]
  | succ b ih =>
    have he : symmetricProduct (b+1) c=symmetricProduct b c*low := by
      unfold symmetricProduct
      rw [pow_succ]
      ring
    rw [he,show low=1+C 1*X by unfold low; simp,bitConv_coeff]
    cases k with
    | zero =>
      simp [bitConv,shift]
      exact symmetricProduct_positive b c 1 (by omega)
    | succ k =>
      simp [bitConv,shift]
      have hh := symmetric_left_strict (symmetricProduct_symm b c)
        (fun i hi => ih i hi) (i:=k) (j:=k+1+1) (by omega) (by omega)
      linarith only [hh]

/-- Left-pair strict order of low^a+z. The binomial part is symmetric
and strictly increasing to its midpoint; its extra unit at rank one
is absorbed by integral strictness. -/
theorem low_plus_X_left {a i j : ℕ} (ha : 1    ≤    a) (hij : i    <    j) (hleft : i+j    <    a) :
    ((low^a+X : Polynomial ℤ).coeff i)    ≤    ((low^a+X : Polynomial ℤ).coeff j) := by
  have h := symmetric_left_strict (symmetricProduct_symm a 0)
    (symmetricProduct_strict_prefix a 0) (i:=i) (j:=j) hij (by omega)
  simp [symmetricProduct] at h
  rw [coeff_add,coeff_add]
  have hXi : (X:Polynomial ℤ).coeff i    ≤    1 := by
    simp [coeff_X]; split <;> norm_num
  have hXj : 0    ≤    (X:Polynomial ℤ).coeff j := X_nonneg j
  omega

/-- The padded sequence has the same left-pair property even when
the smaller rank is negative. -/
theorem low_plus_X_left_pad (a : ℕ) (ha : 1    ≤    a) (i j : ℤ)
    (hij : i    <    j) (hleft : i+j    <    (a:ℤ)) :
    pad (low^a+X).coeff i    ≤    pad (low^a+X).coeff j := by
  have hnon : ∀ k, 0    ≤    (low^a+X).coeff k := by
    intro k
    rw [coeff_add]
    exact add_nonneg (coeffNonneg_pow low_nonneg a k) (X_nonneg k)
  by_cases hi : 0    ≤    i
  · have hj : 0    ≤    j := by omega
    simp only [pad,if_pos hi,if_pos hj]
    exact low_plus_X_left ha (by omega) (by omega)
  · by_cases hj : 0    ≤    j
    · simp only [pad,if_neg hi,if_pos hj]
      exact hnon j.toNat
    · simp [pad,hi,hj]

theorem low_coeff_two_gap (a : ℕ) (ha : 4   ≤   a) :
    (low^a).coeff 1+1   <   (low^a).coeff 2 := by
  have h := Nat.choose_succ_right_eq a 1
  have h' : ((Nat.choose a 2:ℕ):ℤ)*2=(a:ℤ)*((a:ℤ)-1) := by
    simp only [Nat.choose_one_right] at h
    have hh : ((Nat.choose a 2:ℕ):ℤ)*2=(a:ℤ)*((a-1:ℕ):ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1   ≤   a)] at hh
    norm_num at hh
    exact hh
  have ha' : (4:ℤ)   ≤   a := by omega
  have hmul := mul_nonneg (show 0   ≤   (a:ℤ)-4 by omega) (show 0   ≤   (a:ℤ)+1 by omega)
  rw [low,coeff_one_add_X_pow,coeff_one_add_X_pow,Nat.choose_one_right]
  nlinarith only [h',hmul]

theorem low_plus_X_left_strict {a i j : ℕ} (hij : i   <   j) (hleft : i+j   <   a) :
    ((low^a+X:Polynomial ℤ).coeff i)   <   ((low^a+X:Polynomial ℤ).coeff j) := by
  have h := symmetric_left_strict (symmetricProduct_symm a 0)
    (symmetricProduct_strict_prefix a 0) (i:=i) (j:=j) hij (by omega)
  simp [symmetricProduct] at h
  rw [coeff_add,coeff_add]
  by_cases h1 : i=1
  · subst i
    have ha : 4   ≤   a := by omega
    have hgap := low_coeff_two_gap a ha
    let t := min j (a-j)
    have ht : 2   ≤   t := by dsimp [t]; omega
    have htm : t   ≤   a/2 := by dsimp [t]; omega
    have hsame : (low^a).coeff j=(low^a).coeff t := by
      unfold t
      by_cases hh : j   ≤   a-j
      · rw [min_eq_left hh]
      · rw [min_eq_right (by omega)]
        simpa [symmetricProduct] using symmetricProduct_symm a 0 j (by omega)
    have hle : (low^a).coeff 2   ≤   (low^a).coeff t := by
      apply increasingChain (m:=a/2) _ ht htm
      intro k hk
      simpa [symmetricProduct] using (symmetricProduct_strict_prefix a 0 k (by omega)).le
    have hXj : 0   ≤   (X:Polynomial ℤ).coeff j := X_nonneg j
    rw [hsame]
    simp
    linarith
  · have hXi : (X:Polynomial ℤ).coeff i=0 := by simp [coeff_X,Ne.symm h1]
    rw [hXi,add_zero]
    exact h.trans_le (le_add_of_nonneg_right (X_nonneg j))

theorem low_plus_X_left_pad_strict (a : ℕ) (i j : ℤ)
    (hij : i   <   j) (hleft : i+j   <   (a:ℤ)) (hj0 : 0   ≤   j) (hja : j   ≤   a) :
    pad (low^a+X).coeff i   <   pad (low^a+X).coeff j := by
  by_cases hi : 0   ≤   i
  · simp only [pad,if_pos hi,if_pos hj0]
    exact low_plus_X_left_strict (by omega) (by omega)
  · simp only [pad,if_neg hi,if_pos hj0,coeff_add]
    have hp : 0   <   (low^a).coeff j.toNat := by
      simpa [low] using weighted_product_positive 0 a j.toNat (by omega)
    linarith [X_nonneg j.toNat]

noncomputable def intervalPoly (l : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (l+1), X^j

theorem intervalPoly_coeff (l i : ℕ) :
    (intervalPoly l).coeff i=if i  ≤  l then 1 else 0 := by
  unfold intervalPoly
  rw [finset_sum_coeff]
  simp only [coeff_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  simp only [Nat.lt_succ_iff]

theorem intervalPoly_telescopes (l : ℕ) :
    (1-X)*intervalPoly l=1-X^(l+1) := by
  induction l with
  | zero => simp [intervalPoly]
  | succ l ih =>
    unfold intervalPoly at ih ⊢
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

def layerDelta (P : Polynomial ℤ) (r : ℕ) : ℤ :=
  P.coeff r-shift P.coeff r

theorem layerDelta_sum (P : Polynomial ℤ) (t : ℕ) :
    ∑ r ∈ Finset.range (t+1), layerDelta P r=P.coeff t := by
  induction t with
  | zero => simp [layerDelta,shift]
  | succ t ih =>
    rw [Finset.sum_range_succ,ih,layerDelta,shift]
    ring

noncomputable def layerSum (P : Polynomial ℤ) (d : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (d/2+1), C (layerDelta P r)*(X^r*intervalPoly (d-2*r))

theorem symmetric_layer_sum (P : Polynomial ℤ) (d : ℕ)
    (hsym : ∀ i  ≤  d, P.coeff i=P.coeff (d-i))
    (hz : ∀ i, d  <  i → P.coeff i=0) : layerSum P d=P := by
  ext i
  unfold layerSum
  rw [finset_sum_coeff]
  simp only [coeff_C_mul,coeff_X_pow_mul',intervalPoly_coeff]
  by_cases hi : i  ≤  d
  · let t := min i (d-i)
    have ht : t  ≤  d/2 := by dsimp [t]; omega
    have he : (∑ r ∈ Finset.range (d/2+1), layerDelta P r *
       (if r  ≤  i then if i-r  ≤  d-2*r then 1 else 0 else 0)) =
        ∑ r ∈ Finset.range (d/2+1), if r  ≤  t then layerDelta P r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      by_cases hrt : r  ≤  t
      · have hri : r  ≤  i := by dsimp [t] at hrt; omega
        have hir : i-r  ≤  d-2*r := by dsimp [t] at hrt; omega
        simp [hrt,hri,hir]
      · by_cases hri : r  ≤  i
        · have hir : ¬ (i-r  ≤  d-2*r) := by dsimp [t] at hrt; omega
          simp [hrt,hri,hir]
        · simp [hrt,hri]
    rw [he,← Finset.sum_filter]
    have hfilter : (Finset.range (d/2+1)).filter (fun r=>r  ≤  t)=Finset.range (t+1) := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [hfilter,layerDelta_sum]
    unfold t
    by_cases hh : i  ≤  d-i
    · rw [min_eq_left hh]
    · rw [min_eq_right (by omega),← hsym i hi]
  · rw [hz i (by omega)]
    apply Finset.sum_eq_zero
    intro r hr
    have hr' := Finset.mem_range.mp hr
    by_cases hri : r  ≤  i
    · have hir : ¬ (i-r  ≤  d-2*r) := by omega
      simp [hri,hir]
    · simp [hri]

theorem coeff_Xpow_pad (P : Polynomial ℤ) (r k : ℕ) :
    (X^r*P).coeff k=pad P.coeff ((k:ℤ)-r) := by
  rw [coeff_X_pow_mul']
  by_cases h : r  ≤  k
  · have hh : 0  ≤  (k:ℤ)-(r:ℤ) := by omega
    have he : ((k:ℤ)-(r:ℤ)).toNat=k-r := by omega
    simp [h,pad,hh,he]
  · have hh : ¬ (0  ≤  (k:ℤ)-(r:ℤ)) := by omega
    simp [h,pad,hh]

/-- Convolution with an interval telescopes exactly at each adjacent
rank, including its zero padding. -/
theorem layer_coeff_diff (P : Polynomial ℤ) (r l k : ℕ) :
    (P*(X^r*intervalPoly l)).coeff (k+1)-(P*(X^r*intervalPoly l)).coeff k =
      pad P.coeff ((k:ℤ)+1-r)-pad P.coeff ((k:ℤ)-r-l) := by
  let G := P*(X^r*intervalPoly l)
  have he : (1-X)*G=X^r*P-X^(r+l+1)*P := by
    unfold G
    rw [show (1-X)*(P*(X^r*intervalPoly l))=X^r*P*((1-X)*intervalPoly l) by ring,
      intervalPoly_telescopes,mul_sub,mul_one,pow_add,pow_succ]
    ring
  have h := congrArg (fun Q : Polynomial ℤ => Q.coeff (k+1)) he
  change ((1-X)*G).coeff (k+1)=(X^r*P-X^(r+l+1)*P).coeff (k+1) at h
  rw [show (1-X)*G=G-G*X by ring,coeff_sub,coeff_mul_X,coeff_sub,coeff_Xpow_pad,coeff_Xpow_pad] at h
  push_cast at h
  have hidx : (k:ℤ)+1-((r:ℤ)+(l:ℤ)+1)=(k:ℤ)-r-l := by ring
  rwa [hidx] at h

theorem symmetricProduct_zero_above (b c i : ℕ) (hi : b+2*c  <  i) :
    (symmetricProduct b c).coeff i=0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [symmetricProduct_degree]; exact hi)

theorem symmetricProduct_layerDelta_pos (b c r : ℕ) (hr : r  ≤  (b+2*c)/2) :
    0  <  layerDelta (symmetricProduct b c) r := by
  unfold layerDelta
  cases r with
  | zero => simpa [shift] using symmetricProduct_positive b c 0 (by omega)
  | succ r =>
    simp only [shift]
    exact sub_pos.mpr (symmetricProduct_strict_prefix b c r (by omega))

/-- The general strict half-prefix for (low^a+z) convolved with a
symmetric kernel. Each layer has nonnegative adjacent difference and
one positive layer is explicitly selected. -/
theorem lowPlus_convolve_symmetric_strict (a b c k : ℕ) (ha : 1  ≤  a)
    (hk : 2*(k+1)  ≤  a+b+2*c) :
    ((low^a+X)*symmetricProduct b c).coeff k   <  
      ((low^a+X)*symmetricProduct b c).coeff (k+1) := by
  let P := low^a+X
  let Q := symmetricProduct b c
  let d := b+2*c
  have he : layerSum Q d=Q := symmetric_layer_sum Q d
    (symmetricProduct_symm b c) (symmetricProduct_zero_above b c)
  change (P*Q).coeff k  <  (P*Q).coeff (k+1)
  rw [← he,layerSum,Finset.mul_sum,finset_sum_coeff,finset_sum_coeff]
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  have hdiff : ∀ r∈Finset.range (d/2+1),
    0  ≤  (P*(C (layerDelta Q r)*(X^r*intervalPoly (d-2*r)))).coeff (k+1)-
        (P*(C (layerDelta Q r)*(X^r*intervalPoly (d-2*r)))).coeff k := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [show P*(C (layerDelta Q r)*(X^r*intervalPoly (d-2*r)))=
      C (layerDelta Q r)*(P*(X^r*intervalPoly (d-2*r))) by ring,coeff_C_mul,coeff_C_mul,← mul_sub,layer_coeff_diff]
    apply mul_nonneg
    · exact (symmetricProduct_layerDelta_pos b c r (by omega)).le
    · apply sub_nonneg.mpr
      exact low_plus_X_left_pad a ha _ _ (by omega) (by omega)
  let r₀ := k+1-a
  have hr₀ : r₀∈Finset.range (d/2+1) := Finset.mem_range.mpr (by dsimp [r₀,d]; omega)
  apply Finset.sum_pos' hdiff
  refine ⟨r₀,hr₀,?_⟩
  rw [show P*(C (layerDelta Q r₀)*(X^r₀*intervalPoly (d-2*r₀)))=
      C (layerDelta Q r₀)*(P*(X^r₀*intervalPoly (d-2*r₀))) by ring,coeff_C_mul,coeff_C_mul,← mul_sub,layer_coeff_diff]
  apply mul_pos
  · exact symmetricProduct_layerDelta_pos b c r₀ (by dsimp [d,r₀]; omega)
  · apply sub_pos.mpr
    exact low_plus_X_left_pad_strict a _ _ (by dsimp [d,r₀]; omega)
      (by dsimp [d,r₀]; omega) (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)

def HalfPrefix (P : Polynomial ℤ) (d : ℕ) : Prop :=
  ∀ k, 2*(k+1) ≤ d → P.coeff k ≤ P.coeff (k+1)

theorem shifted_halfPrefix {P : Polynomial ℤ} {d : ℕ}
    (h : HalfPrefix P d) (hn : ∀ i, 0 ≤ P.coeff i) (r : ℕ) :
    HalfPrefix (X^r*P) (d+2*r) := by
  intro k hk
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases hr : r ≤ k
  · simp only [if_pos hr,if_pos (by omega : r ≤ k+1)]
    rw [show k+1-r=k-r+1 by omega]
    exact h (k-r) (by omega)
  · simp only [if_neg hr]
    split
    · exact hn _
    · rfl

theorem high_binomial_expansion (b : ℕ) :
    high^b=∑ j ∈ Finset.range (b+1), C (b.choose j:ℤ)*(X^j*low^(b-j)) := by
  rw [show high=X+low by unfold high low; ring,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [C_eq_natCast]
  ring

theorem fullPair_difference_expansion (c : ℕ) :
    fullPair^c=paired^c+∑ r ∈ Finset.range c,
      C (c.choose (r+1):ℤ)*(X^(2*(r+1))*paired^(c-(r+1))) := by
  rw [show fullPair=X^2+paired by rw [fullPair_eq]; unfold paired; ring,add_pow,Finset.sum_range_succ']
  simp only [pow_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [← pow_mul,C_eq_natCast]
  ring

theorem low_high_paired_expansion (a b c : ℕ) :
    low^a*high^b*paired^c=∑ j ∈ Finset.range (b+1),
      C (b.choose j:ℤ)*(X^j*symmetricProduct (a+(b-j)) c) := by
  rw [high_binomial_expansion,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  unfold symmetricProduct
  rw [pow_add]
  ring

theorem low_high_paired_halfPrefix (a b c : ℕ) :
    HalfPrefix (low^a*high^b*paired^c) (a+b+2*c) := by
  intro k hk
  rw [low_high_paired_expansion,finset_sum_coeff,finset_sum_coeff]
  apply Finset.sum_le_sum
  intro j hj
  rw [coeff_C_mul,coeff_C_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj' := Finset.mem_range.mp hj
  have h := shifted_halfPrefix
    (symmetricProduct_prefix (a+(b-j)) c) (symmetricProduct_noHoles _ _).1 j k
    (by omega : 2*(k+1) ≤ a+(b-j)+2*c+2*j)
  exact h

theorem lowPlus_high_paired_expansion (a b c : ℕ) :
    (low^a+X)*high^b*paired^c=∑ j ∈ Finset.range (b+1),
      C (b.choose j:ℤ)*(X^j*((low^a+X)*symmetricProduct (b-j) c)) := by
  rw [high_binomial_expansion,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  unfold symmetricProduct
  ring

theorem lowPlus_high_paired_strict (a b c k : ℕ) (ha : 1 ≤ a) (hk : 2*(k+1) ≤ a+b+2*c) :
    ((low^a+X)*high^b*paired^c).coeff k  <  ((low^a+X)*high^b*paired^c).coeff (k+1) := by
  rw [lowPlus_high_paired_expansion,finset_sum_coeff,finset_sum_coeff]
  apply Finset.sum_lt_sum
  · intro j hj
    rw [coeff_C_mul,coeff_C_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hj' := Finset.mem_range.mp hj
    have h : HalfPrefix ((low^a+X)*symmetricProduct (b-j) c) (a+(b-j)+2*c) :=
      fun i hi => (lowPlus_convolve_symmetric_strict a (b-j) c i ha hi).le
    have hnon : ∀ i, 0 ≤ ((low^a+X)*symmetricProduct (b-j) c).coeff i :=
      coeffNonneg_mul (fun i=>by rw [coeff_add]; exact add_nonneg (coeffNonneg_pow low_nonneg a i) (X_nonneg i))
        (symmetricProduct_noHoles _ _).1
    exact shifted_halfPrefix h hnon j k (by omega)
  · refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp only [Nat.choose_zero_right,Nat.cast_one,C_1,pow_zero,one_mul,Nat.sub_zero]
    exact lowPlus_convolve_symmetric_strict a b c k ha hk

/-- Expand all extra double-occupancy weights as nonnegative shifts
of symmetric core products. The unshifted term is the strictly rising
(low^a+z)*high^b*paired^c polynomial. -/
theorem uncorrected_general_expansion (a b c : ℕ) :
    uncorrected a b c=(low^a+X)*high^b*paired^c+
      ∑ r ∈ Finset.range c,
        C (c.choose (r+1):ℤ)*(X^(2*(r+1))*(low^a*high^b*paired^(c-(r+1)))) := by
  unfold uncorrected reference switched
  rw [pow_add,pow_add]
  have h : low^a*low^c*(high^b*high^c)=low^a*high^b*fullPair^c := by
    unfold fullPair
    rw [mul_pow]
    ring
  rw [h,fullPair_difference_expansion,mul_add,Finset.mul_sum]
  have he : low^a*high^b*paired^c+X*(high^b*paired^c)=(low^a+X)*high^b*paired^c := by ring
  rw [← add_right_comm,he]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem uncorrected_general_half_prefix (a b c k : ℕ) (ha : 1 ≤ a) (hk : 2*(k+1) ≤ a+b+2*c) :
    (uncorrected a b c).coeff k < (uncorrected a b c).coeff (k+1) := by
  rw [uncorrected_general_expansion,coeff_add,coeff_add,finset_sum_coeff,finset_sum_coeff]
  apply add_lt_add_of_lt_of_le (lowPlus_high_paired_strict a b c k ha hk)
  apply Finset.sum_le_sum
  intro r hr
  rw [coeff_C_mul,coeff_C_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr' := Finset.mem_range.mp hr
  have h := low_high_paired_halfPrefix a b (c-(r+1))
  have hnon := coeffNonneg_mul (coeffNonneg_mul (coeffNonneg_pow low_nonneg a)
    (fun i=>by have h := (rankBounds_pow_bit 2 (by norm_num) (by norm_num) b).1 i; simpa [high] using h))
    (coeffNonneg_pow (fun i=>(noHoles_paired_pow 1).1 i) (c-(r+1)))
  have hh : ∀ i, 0 ≤ (low^a*high^b*paired^(c-(r+1))).coeff i := by
    intro i
    simpa using hnon i
  exact shifted_halfPrefix h hh (2*(r+1)) k (by omega)

theorem actual_general_half_prefix (a b c k : ℕ) (hk : 2*(k+1) ≤ a+b+2*c) :
    (omissionPoly a b c).coeff k < (omissionPoly a b c).coeff (k+1) := by
  by_cases ha : a=0
  · exact actual_half_prefix a b c k (by omega) hk
  · rw [actual_eq_uncorrected a b c ha]
    exact uncorrected_general_half_prefix a b c k (by omega) hk

theorem actual_firstMode_general_half (a b c p : ℕ)
    (hp : FirstMode (omissionPoly a b c).coeff p) : (a+b+2*c)/2 ≤ p := by
  by_contra hn
  exact (not_lt_of_ge (hp.1 (p+1))) (actual_general_half_prefix a b c p (by omega))

end ShortSpider
