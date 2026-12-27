import ShortSpider.Weight

namespace ShortSpider

open Polynomial Classical
open scoped BigOperators

noncomputable section

abbrev Arms (a b c : ℕ) :=
  (Fin a → Bool) × ((Fin b → Bool × Bool) × (Fin c → Bool × Bool × Bool))

/-- Local arm rules. Flag `bad` fixes every root to be omitted, for the
center-domination correction. -/
def valid1 (h bad u : Bool) : Prop :=
  (u = true ∨ h = true) ∧ (bad = false ∨ u = false)

def valid2 (bad : Bool) (v : Bool × Bool) : Prop :=
  (v.1 = true ∨ v.2 = true) ∧ (bad = false ∨ v.1 = false)

def valid3 (h bad : Bool) (w : Bool × Bool × Bool) : Prop :=
  (w.2.1 = true ∨ w.2.2 = true) ∧ (h = true ∨ w.1 = true ∨ w.2.1 = true) ∧
    (bad = false ∨ w.1 = false)

def ArmsValid {a b c : ℕ} (h bad : Bool) (A : Arms a b c) : Prop :=
  (∀ i, valid1 h bad (A.1 i)) ∧ (∀ i, valid2 bad (A.2.1 i)) ∧
    (∀ i, valid3 h bad (A.2.2 i))

def NoRoot {a b c : ℕ} (A : Arms a b c) : Prop :=
  (∀ i, A.1 i = false) ∧ (∀ i, (A.2.1 i).1 = false) ∧
    (∀ i, (A.2.2 i).1 = false)

theorem armsValid_trueFlag_iff {a b c : ℕ} (h : Bool) (A : Arms a b c) :
    ArmsValid h true A ↔ ArmsValid h false A ∧ NoRoot A := by
  unfold ArmsValid NoRoot valid1 valid2 valid3
  simp only [Bool.true_eq_false, false_or, or_true, and_true, and_imp, true_or,
    Bool.false_eq_true, forall_and]
  tauto

theorem configValid_true_iff {a b c : ℕ} (A : Arms a b c) :
    ConfigValid (a:=a) (b:=b) (c:=c) (true,A) ↔ ArmsValid true false A := by
  unfold ConfigValid ArmsValid valid1 valid2 valid3
  simp

theorem configValid_false_iff {a b c : ℕ} (A : Arms a b c) :
    ConfigValid (a:=a) (b:=b) (c:=c) (false,A) ↔
      ArmsValid false false A ∧ ¬ ArmsValid false true A := by
  rw [armsValid_trueFlag_iff]
  have hn : ¬ NoRoot A ↔ (∃ i, A.1 i = true) ∨
      (∃ i, (A.2.1 i).1 = true) ∨ (∃ i, (A.2.2 i).1 = true) := by
    unfold NoRoot
    rw [not_and_or,not_and_or]
    push_neg
    simp only [Bool.not_eq_false]
  unfold ConfigValid
  simp only [Prod.fst,Prod.snd,Bool.false_eq_true,false_or,or_false]
  rw [← hn]
  unfold ArmsValid valid1 valid2 valid3
  simp only [Bool.false_eq_true,false_or,or_false,true_or,and_true]
  tauto

def armsGF {a b c : ℕ} (z : Polynomial ℤ) (h bad : Bool) : Polynomial ℤ :=
  ∑ A : Arms a b c, if ArmsValid h bad A then armWeight z A.1 A.2.1 A.2.2 else 0

/-- The weighted sum of independent local conditions factors arm by arm. -/
theorem independent_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : κ → Prop) [DecidablePred P]
    [DecidablePred (fun f : ι → κ => ∀ i, P (f i))] (w : κ → Polynomial ℤ) :
    (∑ f : ι → κ, if ∀ i, P (f i) then ∏ i, w (f i) else 0) =
      (∑ x : κ, if P x then w x else 0) ^ Fintype.card ι := by
  classical
  calc
    _ = ∑ f : ι → κ, ∏ i, if P (f i) then w (f i) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : ∀ i, P (f i)
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        rw [if_pos (h i)]
      · simp only [h, if_false]
        push_neg at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    _ = ∏ i : ι, ∑ x : κ, if P x then w x else 0 :=
      (Fintype.prod_sum (κ:=fun _ : ι => κ) (fun _ x => if P x then w x else 0)).symm
    _ = _ := Finset.prod_const _

def localGF1 (z : Polynomial ℤ) (h bad : Bool) : Polynomial ℤ :=
  ∑ u : Bool, if valid1 h bad u then bitWeight z u else 0

def localGF2 (z : Polynomial ℤ) (bad : Bool) : Polynomial ℤ :=
  ∑ v : Bool × Bool, if valid2 bad v then pairWeight z v else 0

def localGF3 (z : Polynomial ℤ) (h bad : Bool) : Polynomial ℤ :=
  ∑ w : Bool × Bool × Bool, if valid3 h bad w then tripleWeight z w else 0

theorem armsGF_factor {a b c : ℕ} (z : Polynomial ℤ) (h bad : Bool) :
    armsGF (a:=a) (b:=b) (c:=c) z h bad =
      (localGF1 z h bad)^a * (localGF2 z bad)^b * (localGF3 z h bad)^c := by
  classical
  let w1 := fun u : Fin a → Bool =>
    if ∀ i, valid1 h bad (u i) then ∏ i, bitWeight z (u i) else 0
  let w2 := fun v : Fin b → Bool × Bool =>
    if ∀ i, valid2 bad (v i) then ∏ i, pairWeight z (v i) else 0
  let w3 := fun w : Fin c → Bool × Bool × Bool =>
    if ∀ i, valid3 h bad (w i) then ∏ i, tripleWeight z (w i) else 0
  have hs (A : Arms a b c) :
      (if ArmsValid h bad A then armWeight z A.1 A.2.1 A.2.2 else 0) =
        w1 A.1 * w2 A.2.1 * w3 A.2.2 := by
    dsimp [w1,w2,w3,ArmsValid,armWeight]
    by_cases h1 : ∀ i, valid1 h bad (A.1 i) <;>
      by_cases h2 : ∀ i, valid2 bad (A.2.1 i) <;>
      by_cases h3 : ∀ i, valid3 h bad (A.2.2 i) <;>
      simp [h1,h2,h3]
  unfold armsGF
  simp_rw [hs]
  have hf : (∑ A : Arms a b c, w1 A.1 * w2 A.2.1 * w3 A.2.2) =
      (∑ u, w1 u) * (∑ v, w2 v) * (∑ w, w3 w) := by
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hf]
  have h1 : (∑ u, w1 u) = (localGF1 z h bad)^a := by
    unfold w1 localGF1
    simpa only [Fintype.card_fin] using
      (independent_sum (ι:=Fin a) (valid1 h bad) (bitWeight z))
  have h2 : (∑ v, w2 v) = (localGF2 z bad)^b := by
    unfold w2 localGF2
    simpa only [Fintype.card_fin] using
      (independent_sum (ι:=Fin b) (valid2 bad) (pairWeight z))
  have h3 : (∑ w, w3 w) = (localGF3 z h bad)^c := by
    unfold w3 localGF3
    simpa only [Fintype.card_fin] using
      (independent_sum (ι:=Fin c) (valid3 h bad) (tripleWeight z))
  rw [h1,h2,h3]

theorem localGF1_TF (z : Polynomial ℤ) : localGF1 z true false = 1+z := by
  simp [localGF1,Fintype.sum_bool,valid1,bitWeight]
theorem localGF2_F (z : Polynomial ℤ) : localGF2 z false = 1+2*z := by
  simp [localGF2,Fintype.sum_prod_type,Fintype.sum_bool,valid2,pairWeight,bitWeight]
  ring
theorem localGF3_TF (z : Polynomial ℤ) : localGF3 z true false = 1+3*z+2*z^2 := by
  simp [localGF3,Fintype.sum_prod_type,Fintype.sum_bool,valid3,tripleWeight,bitWeight]
  ring
theorem localGF1_FF (z : Polynomial ℤ) : localGF1 z false false = 1 := by
  simp [localGF1,Fintype.sum_bool,valid1,bitWeight]
theorem localGF3_FF (z : Polynomial ℤ) : localGF3 z false false = 1+3*z+z^2 := by
  simp [localGF3,Fintype.sum_prod_type,Fintype.sum_bool,valid3,tripleWeight,bitWeight]
  ring
theorem localGF1_FT (z : Polynomial ℤ) : localGF1 z false true = 0 := by
  simp [localGF1,Fintype.sum_bool,valid1,bitWeight]
theorem localGF2_T (z : Polynomial ℤ) : localGF2 z true = z := by
  simp [localGF2,Fintype.sum_prod_type,Fintype.sum_bool,valid2,pairWeight,bitWeight]
theorem localGF3_FT (z : Polynomial ℤ) : localGF3 z false true = z+z^2 := by
  simp [localGF3,Fintype.sum_prod_type,Fintype.sum_bool,valid3,tripleWeight,bitWeight]
  ring

theorem configGF_partition (a b c : ℕ) (z : Polynomial ℤ) :
    (∑ C : Config a b c, if ConfigValid C then configWeight z C else 0) =
      armsGF (a:=a) (b:=b) (c:=c) z true false +
        z*(armsGF (a:=a) (b:=b) (c:=c) z false false -
          armsGF (a:=a) (b:=b) (c:=c) z false true) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : (∑ A : Arms a b c, if ConfigValid (a:=a) (b:=b) (c:=c) (true,A) then
      configWeight z (true,A) else 0) = armsGF (a:=a) (b:=b) (c:=c) z true false := by
    unfold armsGF
    apply Finset.sum_congr rfl
    intro A _
    simp only [configValid_true_iff,configWeight,bitWeight,if_true,one_mul]
  have hfalse : (∑ A : Arms a b c, if ConfigValid (a:=a) (b:=b) (c:=c) (false,A) then
      configWeight z (false,A) else 0) = z*(armsGF (a:=a) (b:=b) (c:=c) z false false - armsGF (a:=a) (b:=b) (c:=c) z false true) := by
    unfold armsGF
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    simp only [configValid_false_iff,configWeight,bitWeight,Bool.false_eq_true,if_false]
    have hb : ArmsValid false true A → ArmsValid false false A :=
      fun h => ((armsValid_trueFlag_iff false A).mp h).1
    by_cases h1 : ArmsValid false false A <;> by_cases h2 : ArmsValid false true A <;>
      simp_all
  rw [htrue,hfalse]

/-- Fully symbolic generating function of the actual short-arm spider.
The correction term subtracts center-undominated configurations. -/
theorem omissionPoly_formula (a b c : ℕ) :
    omissionPoly a b c =
      (1+X)^(a+c)*(1+2*X)^(b+c) +
      X*((1+2*X)^b*(1+3*X+X^2)^c -
        (if a=0 then X^(b+c)*(1+X)^c else 0)) := by
  rw [omissionPoly_eq_configs, configGF_partition]
  simp only [armsGF_factor, localGF1_TF, localGF2_F, localGF3_TF, localGF1_FF,
    localGF3_FF, localGF1_FT, localGF2_T, localGF3_FT, one_pow, one_mul]
  have h : (1+3*X+2*X^2 : Polynomial ℤ) = (1+X)*(1+2*X) := by ring
  have h' : (X+X^2 : Polynomial ℤ) = X*(1+X) := by ring
  rw [h,h',mul_pow,mul_pow,pow_add,pow_add]
  by_cases ha : a=0
  · subst a
    simp only [zero_pow, pow_zero, if_true, one_mul, zero_add]
    ring
  · simp only [ha, if_false, zero_pow (Nat.pos_of_ne_zero ha).ne', zero_mul, sub_zero]
    ring

theorem coeff_formula (a b c k : ℕ) (hk : k ≤ order a b c) :
    (ShortSpider_coeff a b c (order a b c-k) : ℤ) =
    ((1+X)^(a+c)*(1+2*X)^(b+c) +
      X*((1+2*X)^b*(1+3*X+X^2)^c -
        (if a=0 then X^(b+c)*(1+X)^c else 0)) : Polynomial ℤ).coeff k := by
  rw [← omissionPoly_formula, coeff_omissionPoly a b c k hk]

end

end ShortSpider
