import ShortSpider.WeightedBounds
import ShortSpider.Convolution

namespace ShortSpider
open Polynomial

/-- The key Newton induction step for multiplication by a linear
factor. K and L are the distances from the new coefficient index to
the left and right endpoints. The two existing Newton inequalities
give the mixed determinant bound. The remaining reserve is a square. -/
theorem newton_four {A B C D K L w : ℝ}
    (hK : 1≤K) (hL : 1≤L) (_hA : 0≤A) (hB : 0<B) (hC : 0<C)
    (hD : 0≤D) (hw : 0≤w)
    (hprev : K*(L+1)*A*C ≤ (K-1)*L*B^2)
    (hnext : (K+1)*L*B*D ≤ K*(L-1)*C^2) :
    (K+1)*(L+1)*(B+w*A)*(D+w*C) ≤ K*L*(C+w*B)^2 := by
  have hK0 : 0<K := by linarith
  have hL0 : 0<L := by linarith
  have hKm : 0≤K-1 := by linarith
  have hLm : 0≤L-1 := by linarith
  have h₁ := mul_le_mul hprev hnext (by positivity : 0≤(K+1)*L*B*D)
    (by positivity : 0≤(K-1)*L*B^2)
  have hm : (K+1)*(L+1)*A*D ≤ (K-1)*(L-1)*B*C := by
    apply le_of_mul_le_mul_left _ (show 0<K*L*B*C by positivity)
    nlinarith only [h₁]
  have h₂ := mul_le_mul_of_nonneg_left hprev
    (show 0≤(K+1)*L*w^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hnext
    (show 0≤K*(L+1) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hm
    (show 0≤K*L*w by positivity)
  have h₅ := sq_nonneg (K*C-L*w*B)
  apply le_of_mul_le_mul_left _ (show 0<K*L by positivity)
  nlinarith only [h₂,h₃,h₄,h₅]

/-- Newton inequalities indexed by the actual coefficient position.
Cross-multiplied formulation includes the case of a zero coefficient
outside degree. -/
def Newton (P : Polynomial ℤ) (m : ℕ) : Prop :=
  ∀ k : ℕ, 0<k → k<m →
    ((k+1:ℕ):ℤ)*((m:ℤ)-(k:ℤ)+1)*P.coeff (k-1)*P.coeff (k+1)
      ≤ (k:ℤ)*((m:ℤ)-(k:ℤ))*(P.coeff k)^2

theorem newton_one : Newton 1 0 := by
  intro k hk hm
  omega

theorem newton_mul_bit {P : Polynomial ℤ} {m : ℕ}
    (hr : RankBounds P m) (h0 : 0<P.coeff 0) (h : Newton P m)
    (w : ℤ) (hw : 0≤w) :
    Newton (P*(1+C w*X)) (m+1) := by
  intro k hk hkm
  have hk₁ : 1≤k := by omega
  have hk₂ : k≤m := by omega
  let A : ℝ := if k=1 then 0 else (P.coeff (k-2):ℝ)
  let B : ℝ := P.coeff (k-1)
  let C' : ℝ := P.coeff k
  let D : ℝ := P.coeff (k+1)
  let K : ℝ := k
  let L : ℝ := (m:ℝ)+1-(k:ℝ)
  have hK : 1≤K := by dsimp [K]; exact_mod_cast hk₁
  have hL : 1≤L := by
    have hkm : (k:ℝ)≤(m:ℝ) := by exact_mod_cast hk₂
    dsimp [L]
    linarith
  have hA : 0≤A := by
    unfold A
    split
    · exact le_rfl
    · exact_mod_cast hr.1 (k-2)
  have hB : 0<B := by
    dsimp [B]
    exact_mod_cast rankBounds_pos hr h0 (k-1) (by omega)
  have hC : 0<C' := by
    dsimp [C']
    exact_mod_cast rankBounds_pos hr h0 k hk₂
  have hD : 0≤D := by
    dsimp [D]
    exact_mod_cast hr.1 (k+1)
  have hprev : K*(L+1)*A*C' ≤ (K-1)*L*B^2 := by
    by_cases he : k=1
    · subst k
      norm_num [A,K,L]
    · have hh := h (k-1) (by omega) (by omega)
      have h₁ : k-1+1=k := by omega
      have h₂ : k-1-1=k-2 := by omega
      rw [h₁,h₂] at hh
      have hh' : ((k:ℝ))*((m:ℝ)-(↑(k-1):ℝ)+1)*↑(P.coeff (k-2))*↑(P.coeff k)
          ≤ (↑(k-1):ℝ)*((m:ℝ)-(↑(k-1):ℝ))*(↑(P.coeff (k-1)):ℝ)^2 := by exact_mod_cast hh
      simp only [A,he,if_false,K,L,B,C']
      rw [Nat.cast_sub hk₁] at hh'
      push_cast at hh'
      nlinarith only [hh']
  have hnext : (K+1)*L*B*D ≤ K*(L-1)*C'^2 := by
    by_cases he : k=m
    · have hd : P.coeff (k+1)=0 := rankBounds_zero_above hr (by omega)
      subst k
      simp [D,hd,K,L]
    · have hh := h k hk (by omega)
      have hh' : ((k:ℝ)+1)*((m:ℝ)-(k:ℝ)+1)*↑(P.coeff (k-1))*↑(P.coeff (k+1))
          ≤ (k:ℝ)*((m:ℝ)-(k:ℝ))*(↑(P.coeff k):ℝ)^2 := by exact_mod_cast hh
      unfold K L B D C'
      nlinarith only [hh']
  have hn := newton_four hK hL hA hB hC hD (by exact_mod_cast hw : (0:ℝ)≤(w:ℝ)) hprev hnext
  have hk_succ : k=(k-1)+1 := by omega
  have hmid := coeff_mul_bit_succ P w (k-1)
  rw [show k-1+1=k by omega] at hmid
  have hlo : ((P*(1+Polynomial.C w*X)).coeff (k-1):ℝ)=B+(w:ℝ)*A := by
    by_cases he : k=1
    · subst k
      simp [coeff_mul_bit_zero,A,B]
    · have hcoef := coeff_mul_bit_succ P w (k-2)
      rw [show k-2+1=k-1 by omega] at hcoef
      simp only [A,B,he,if_false,hcoef,Int.cast_add,Int.cast_mul]
  have hhi := coeff_mul_bit_succ P w k
  have hnew : ((k:ℝ)+1)*((m:ℝ)+1-(k:ℝ)+1)*↑((P*(1+C w*X)).coeff (k-1))*↑((P*(1+C w*X)).coeff (k+1))
      ≤ (k:ℝ)*((m:ℝ)+1-(k:ℝ))*(↑((P*(1+C w*X)).coeff k):ℝ)^2 := by
    rw [hlo,hmid,hhi]
    push_cast
    dsimp [K,L,B,C',D] at hn
    nlinarith only [hn]
  exact_mod_cast hnew

theorem weighted_product_newton (p q : ℕ) :
    Newton ((1+X)^q*(1+2*X)^p) (q+p) := by
  have hq : ∀ q : ℕ, Newton ((1+X)^q) q := by
    intro q
    induction q with
    | zero => simpa using newton_one
    | succ q ih =>
      rw [pow_succ]
      have hr : RankBounds ((1+X : Polynomial ℤ)^q) q := by
        simpa using rankBounds_pow_bit 1 (by norm_num) (by norm_num) q
      simpa using newton_mul_bit hr
        (by simp [coeff_zero_eq_eval_zero]) ih 1 (by norm_num)
  induction p with
  | zero => simpa using hq q
  | succ p ih =>
    rw [pow_succ,← mul_assoc]
    simpa [Nat.add_assoc] using newton_mul_bit
      (weighted_product_rankBounds p q)
      (by simp [coeff_zero_eq_eval_zero]) ih 2 (by norm_num)

/-- Exact Newton reserve in difference form, with no division. -/
theorem newton_reserve {P : Polynomial ℤ} {m k : ℕ} (h : Newton P m)
    (hk : 0<k) (hm : k<m) :
    (k:ℤ)*((m:ℤ)-(k:ℤ))*(P.coeff k^2-P.coeff (k-1)*P.coeff (k+1)) ≥
    ((m:ℤ)+1)*P.coeff (k-1)*P.coeff (k+1) := by
  have ht := h k hk hm
  push_cast at ht
  nlinarith only [ht]

/-- A Newton sequence with nonnegative coefficients has ordinary LC. -/
theorem newton_lc {P : Polynomial ℤ} {m k : ℕ} (h : Newton P m)
    (hr : RankBounds P m) (hk : 0<k) :
    P.coeff (k-1)*P.coeff (k+1) ≤ P.coeff k^2 := by
  by_cases hm : k<m
  · have hdiff := newton_reserve h hk hm
    have hpos : 0<(k:ℤ)*((m:ℤ)-(k:ℤ)) := mul_pos (by exact_mod_cast hk) (by omega)
    have hn : 0≤((m:ℤ)+1)*P.coeff (k-1)*P.coeff (k+1) :=
      mul_nonneg (mul_nonneg (by positivity) (hr.1 _)) (hr.1 _)
    have hh := hn.trans hdiff
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hpos)
  · have hz : P.coeff (k+1)=0 := rankBounds_zero_above hr (by omega)
    simpa [hz] using sq_nonneg (P.coeff k)

end ShortSpider
