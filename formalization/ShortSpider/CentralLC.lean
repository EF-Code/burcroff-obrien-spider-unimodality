import ShortSpider.CorrectionLC

namespace ShortSpider
open Polynomial

theorem reference_newton (a b c : ℕ) :
    Newton (reference a b c) (a+b+2*c) := by
  have h := weighted_product_newton (b+c) (a+c)
  simpa [reference,low,high,show a+c+(b+c)=a+b+2*c by omega] using h

/-- A simpler sufficient criterion for the central determinant, as
the central suppression reserve dominates the entire negative mixed
term. -/
theorem central_lc_from_suppression {P S : Polynomial ℤ} {m k : ℕ}
    (hP : RankBounds P m) (hNew : Newton P m)
    (hS : ∀ i : ℕ, 0   ≤   S.coeff i) (hLC : SeqLC S.coeff) (hLR : LR S.coeff P.coeff)
    (hk : 2   ≤   k) (hkm : k   <   m)
    (hsupp : (m:ℤ)*S.coeff (k-2)   ≤   P.coeff (k-2)) :
    (P+X*S).coeff (k-1)*(P+X*S).coeff (k+1)   ≤   ((P+X*S).coeff k)^2 := by
  have hprev := (hP.2 (k-2)).1
  rw [show k-2+1=k-1 by omega] at hprev
  have hprev' : ((m:ℤ)-(k:ℤ)+2)*P.coeff (k-2)   ≤   ((k:ℤ)-1)*P.coeff (k-1) := by
    rw [Nat.cast_sub hk] at hprev
    norm_num at hprev
    nlinarith only [hprev]
  have h₁ := mul_le_mul_of_nonneg_left hsupp (show 0  ≤  (m:ℤ)-(k:ℤ)+2 by omega)
  have h₂ : (k:ℤ)*((m:ℤ)-(k:ℤ))   ≤   (m:ℤ)*((m:ℤ)-(k:ℤ)+2) := by
    have h₃ := mul_le_mul_of_nonneg_right (show (k:ℤ)  ≤  m by omega) (show 0  ≤  (m:ℤ)-(k:ℤ) by omega)
    nlinarith only [h₃,show (0:ℤ)  ≤  m by positivity]
  have h₄ := mul_le_mul_of_nonneg_right h₂ (hS (k-2))
  have h₅ := mul_le_mul_of_nonneg_right (show (k:ℤ)-1  ≤  (m:ℤ)+1 by omega) (hP.1 (k-1))
  have hs : (k:ℤ)*((m:ℤ)-(k:ℤ))*S.coeff (k-2)  ≤  ((m:ℤ)+1)*P.coeff (k-1) := by
    nlinarith only [hprev',h₁,h₄,h₅]
  have hJ := newton_reserve hNew (k:=k) (by omega) hkm
  have hM := mul_le_mul_of_nonneg_right hs (hP.1 (k+1))
  have hres : P.coeff (k+1)*S.coeff (k-2)   ≤   P.coeff k^2-P.coeff (k-1)*P.coeff (k+1) := by
    have hpos : 0  <  (k:ℤ)*((m:ℤ)-(k:ℤ)) := mul_pos (by omega) (by omega)
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hJ,hM]
  have hLR' := hLR (k-1) k (by omega)
  have hLC' := hLC (k-2)
  rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hLC'
  have hnon := mul_nonneg (hP.1 k) (hS (k-1))
  have hmid : (P.coeff (k-1)+S.coeff (k-2))*(P.coeff (k+1)+S.coeff k)   ≤  
      (P.coeff k+S.coeff (k-1))^2 := by
    nlinarith only [hres,hLR',hLC',hnon]
  have hcoef : ∀ i, (P+X*S).coeff (i+1)=P.coeff (i+1)+S.coeff i := by
    intro i
    rw [coeff_add,mul_comm X,coeff_mul_X]
  have he : k-1=k-2+1 := by omega
  have he' : k=k-1+1 := by omega
  rw [he,hcoef,he.symm,he',hcoef,hcoef]
  simpa only [show k-1+1+1=k+1 by omega,show k-1+1=k by omega] using hmid

theorem scale_suppression {a b c : ℕ} (hs : 539  ≤  a+c) (hm : a+b+2*c  ≤  3*(a+c)+2) :
    (a+b+2*c:ℝ)*Real.exp (-((a+c:ℕ):ℝ)/36)  ≤  1 := by
  have h := Analytic.exp_threshold (a+c) hs
  have hs' : (539:ℝ)  ≤  (a:ℝ)+(c:ℝ) := by exact_mod_cast hs
  have hm' : (a:ℝ)+b+2*c  ≤  3*((a:ℝ)+c)+2 := by exact_mod_cast hm
  have hE : Real.exp ((((a+c:ℕ):ℝ)-1)/36)  ≤  Real.exp (((a+c:ℕ):ℝ)/36) :=
    Real.exp_le_exp.mpr (by linarith)
  have hM : (a+b+2*c:ℝ)  ≤  Real.exp (((a+c:ℕ):ℝ)/36) := by
    push_cast at h hE ⊢
    linarith
  rw [show -((a+c:ℕ):ℝ)/36 = -(((a+c:ℕ):ℝ)/36) by ring,Real.exp_neg]
  rw [← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 hM

theorem central_actual_lc (a b c k : ℕ) (hs : 539  ≤  a+c)
    (hm : a+b+2*c  ≤  3*(a+c)+2) (hk : 2  ≤  k) (hkm : k  <  a+b+2*c)
    (hcentral : 8*(a+b+2*c)  ≤  25*(k-2)) :
    (omissionPoly a b c).coeff (k-1)*(omissionPoly a b c).coeff (k+1)
        ≤   ((omissionPoly a b c).coeff k)^2 := by
  have hsupp := successful_suppression a b c (k-2) (by omega) hcentral
  have hsc := scale_suppression hs hm
  have hmul := mul_le_mul_of_nonneg_left hsupp (show 0  ≤  (a+b+2*c:ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hsc
    (show 0  ≤  ((reference a b c).coeff (k-2):ℝ) by exact_mod_cast (reference_rankBounds a b c).1 (k-2))
  have hreal : (a+b+2*c:ℝ)*((successful a b c).coeff (k-2):ℝ)  ≤  ((reference a b c).coeff (k-2):ℝ) := by
    nlinarith only [hmul,hmul']
  rw [omissionPoly_eq_reference]
  apply central_lc_from_suppression (reference_rankBounds a b c) (reference_newton a b c)
    (fun i => (successful_bounded a b c i).1) (successful_lc a b c) (successful_lr_reference a b c) hk hkm
  exact_mod_cast hreal

/-- Common exact central-band unimodality reduction. The strict
prefix, decreasing suffix, and central determinant suffice. -/
theorem analytic_unimodal {P S : Polynomial ℤ} {m : ℕ}
    (hm : 539 ≤ m) (hP : RankBounds P m) (h0 : 0 < P.coeff 0)
    (hNew : Newton P m)
    (hS : ∀ i, 0 ≤ S.coeff i ∧ S.coeff i ≤ P.coeff i)
    (hLC : SeqLC S.coeff) (hLR : LR S.coeff P.coeff)
    (hsupp : ∀ i, 8*m ≤ 25*i → (m:ℤ)*S.coeff i ≤ P.coeff i) :
    ∃ p, HasMode (P+X*S).coeff p := by
  let F := P+X*S
  let L := m/3
  let U := (2*m+1)/3+1
  have hLU : L ≤ U := by dsimp [L,U]; omega
  have hUm : U ≤ m := by dsimp [U]; omega
  have hcoef0 : F.coeff 0=P.coeff 0 := by simp [F]
  have hcoef : ∀ i, F.coeff (i+1)=P.coeff (i+1)+S.coeff i := by
    intro i
    rw [show F=P+X*S by rfl,coeff_add,mul_comm X,coeff_mul_X]
  have hprefix : ∀ i < L, F.coeff i ≤ F.coeff (i+1) := by
    intro i hi
    exact (strict_prefix_from_rankBounds hP h0 S.coeff F.coeff hS hcoef0 hcoef i (by dsimp [L] at hi; omega)).le
  have hSsuffix : ∀ i, 2*m ≤ 3*i+1 → S.coeff (i+1) ≤ S.coeff i := by
    intro i hi
    have hh := reference_suffix hP i hi
    have hrel := hLR i (i+1) (by omega)
    by_cases hp : i ≤ m
    · exact le_of_mul_le_mul_right (hrel.trans (mul_le_mul_of_nonneg_left hh (hS i).1))
        (rankBounds_pos hP h0 i hp)
    · have hz := rankBounds_zero_above hP (i:=i+1) (by omega)
      have hle := (hS (i+1)).2
      rw [hz] at hle
      exact hle.trans (hS i).1
  have hsuffix : ∀ i, U ≤ i → F.coeff (i+1) ≤ F.coeff i := by
    intro i hi
    have hidx : i=i-1+1 := by dsimp [U] at hi; omega
    have hprev := hcoef (i-1)
    rw [← hidx] at hprev
    rw [hcoef,hprev]
    exact add_le_add (reference_suffix hP i (by dsimp [U] at hi; omega))
      (by simpa only [← hidx] using hSsuffix (i-1) (by dsimp [U] at hi; omega))
  have hpos : ∀ i, L ≤ i → i ≤ U → 0 < F.coeff i := by
    intro i hli hi
    have hp := rankBounds_pos hP h0 i (hi.trans hUm)
    cases i with
    | zero => simpa [hcoef0] using hp
    | succ i =>
      rw [hcoef]
      linarith [(hS i).1]
  have hdet : ∀ i, L ≤ i → i+1 < U → F.coeff i*F.coeff (i+2) ≤ F.coeff (i+1)^2 := by
    intro i hi hui
    have hh := central_lc_from_suppression hP hNew (fun j => (hS j).1) hLC hLR
      (k:=i+1) (by dsimp [L] at hi; omega) (by omega : i+1 < m)
      (hsupp (i+1-2) (by dsimp [L] at hi; omega))
    simpa [F] using hh
  let f : ℕ→ℝ := fun i => F.coeff i
  obtain ⟨p,_,_,hp⟩ := centralLogConcavity_hasMode f L U hLU
    (fun i hi => by dsimp [f]; exact_mod_cast hprefix i hi)
    (fun i hi => by dsimp [f]; exact_mod_cast hsuffix i hi)
    (fun i hi hi' => by dsimp [f]; exact_mod_cast hpos i hi hi')
    (fun i hi hi' => by dsimp [f]; exact_mod_cast hdet i hi hi')
  refine ⟨p,?_,?_⟩
  · intro i hi
    have hh := hp.1 i hi
    dsimp [f] at hh
    exact_mod_cast hh
  · intro i hi
    have hh := hp.2 i hi
    dsimp [f] at hh
    exact_mod_cast hh

theorem actual_unimodal_large_small_b (a b c : ℕ) (hs : 539 ≤ a+c)
    (hm : a+b+2*c ≤ 3*(a+c)+2) : ∃ p, HasMode (omissionPoly a b c).coeff p := by
  rw [omissionPoly_eq_reference]
  apply analytic_unimodal (m:=a+b+2*c) (by omega) (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (successful_bounded a b c) (successful_lc a b c) (successful_lr_reference a b c)
  intro i hi
  have hsupp := successful_suppression a b c i (by omega) hi
  have hsc := scale_suppression hs hm
  have hmul := mul_le_mul_of_nonneg_left hsupp (show 0 ≤ (a+b+2*c:ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hsc
    (show 0 ≤ ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 i)
  have hreal : (a+b+2*c:ℝ)*((successful a b c).coeff i:ℝ) ≤ ((reference a b c).coeff i:ℝ) := by
    nlinarith only [hmul,hmul']
  exact_mod_cast hreal

noncomputable def uncorrected (a b c : ℕ) : Polynomial ℤ :=
  reference a b c + X*switched b c

theorem uncorrected_unimodal_large_small_b (a b c : ℕ) (hs : 539 ≤ a+c)
    (hm : a+b+2*c ≤ 3*(a+c)+2) : ∃ p, HasMode (uncorrected a b c).coeff p := by
  unfold uncorrected
  apply analytic_unimodal (m:=a+b+2*c) (by omega) (reference_rankBounds a b c)
    (reference_positive a b c 0 (by omega)) (reference_newton a b c)
    (fun i => ⟨switched_nonneg b c i,switched_le_reference a b c i⟩)
    (switched_lc b c) (switched_lr_reference a b c)
  intro i hi
  have hsupp := switched_suppression a b c i (by omega) hi
  have hsc := scale_suppression hs hm
  have hmul := mul_le_mul_of_nonneg_left hsupp (show 0 ≤ (a+b+2*c:ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_right hsc
    (show 0 ≤ ((reference a b c).coeff i:ℝ) by exact_mod_cast (reference_rankBounds a b c).1 i)
  have hreal : (a+b+2*c:ℝ)*((switched b c).coeff i:ℝ) ≤ ((reference a b c).coeff i:ℝ) := by
    nlinarith only [hmul,hmul']
  exact_mod_cast hreal

end ShortSpider
