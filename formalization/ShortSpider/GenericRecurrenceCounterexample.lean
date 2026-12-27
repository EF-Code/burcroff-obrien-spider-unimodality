import ShortSpider.FastChecks

/-! A counterexample to a generic two-axis mode-propagation rule, not a
counterexample concerning domination polynomials or spider graphs. -/
namespace ShortSpider.GenericRecurrence
open Polynomial
open Exact

def seed (i j : ℕ) : List ℤ :=
  match i,j with
  | 0,0 => [45,240,45,30,15,15]
  | 0,1 => [20,60,20,0]
  | 0,2 => [15,45,160,155,105,100,80]
  | 1,0 => [88,184,144]
  | 1,1 => [364,936,1248,884]
  | 1,2 => [72,108,351,297,198]
  | 2,0 => [994,1036,1288,476,294,98]
  | 2,1 => [405,1035,1245,375]
  | 2,2 => [465,975,1050,1275,900,225]
  | _,_ => []

noncomputable def toPoly : List ℤ→Polynomial ℤ
  | [] => 0
  | x::xs => C x+X*toPoly xs

theorem toPoly_represents (p : List ℤ) : Represents p (toPoly p) := by
  induction p with
  | nil => intro k; simp [toPoly]
  | cons x xs ih =>
    intro k
    cases k with
    | zero => simp [toPoly]
    | succ k =>
      simp only [get_cons_succ,toPoly,coeff_add,coeff_C_succ,zero_add]
      rw [mul_comm X,coeff_mul_X]
      exact ih k

def rowList (p q r : List ℤ) : ℕ→List ℤ
  | 0 => p
  | 1 => q
  | 2 => r
  | n+3 => sh (zipPad (·+·) (zipPad (·+·) (rowList p q r n)
      (rowList p q r (n+1))) (rowList p q r (n+2))) 1

noncomputable def rowPoly (P Q R : Polynomial ℤ) : ℕ→Polynomial ℤ
  | 0 => P
  | 1 => Q
  | 2 => R
  | n+3 => X*(rowPoly P Q R n+rowPoly P Q R (n+1)+rowPoly P Q R (n+2))

theorem rowList_represents {p q r : List ℤ} {P Q R : Polynomial ℤ}
    (hp : Represents p P) (hq : Represents q Q) (hr : Represents r R) :
    ∀ n, Represents (rowList p q r n) (rowPoly P Q R n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact hp
    | 1 => exact hq
    | 2 => exact hr
    | n+3 =>
      rw [rowList,rowPoly]
      have hh := represents_sh (represents_zipAdd (represents_zipAdd
          (ih n (by omega)) (ih (n+1) (by omega))) (ih (n+2) (by omega))) 1
      simpa only [pow_one,mul_comm] using hh

def gridList (i j : ℕ) : List ℤ :=
  rowList (rowList (seed 0 0) (seed 0 1) (seed 0 2) j)
    (rowList (seed 1 0) (seed 1 1) (seed 1 2) j)
    (rowList (seed 2 0) (seed 2 1) (seed 2 2) j) i

noncomputable def gridPoly (i j : ℕ) : Polynomial ℤ :=
  rowPoly (rowPoly (toPoly (seed 0 0)) (toPoly (seed 0 1)) (toPoly (seed 0 2)) j)
    (rowPoly (toPoly (seed 1 0)) (toPoly (seed 1 1)) (toPoly (seed 1 2)) j)
    (rowPoly (toPoly (seed 2 0)) (toPoly (seed 2 1)) (toPoly (seed 2 2)) j) i

theorem grid_represents (i j : ℕ) : Represents (gridList i j) (gridPoly i j) := by
  unfold gridList gridPoly
  exact rowList_represents (rowList_represents (toPoly_represents _) (toPoly_represents _) (toPoly_represents _) _)
    (rowList_represents (toPoly_represents _) (toPoly_represents _) (toPoly_represents _) _)
    (rowList_represents (toPoly_represents _) (toPoly_represents _) (toPoly_represents _) _) _

theorem grid_rec_i (i j : ℕ) :
    gridPoly (i+3) j = X*(gridPoly i j+gridPoly (i+1) j+gridPoly (i+2) j) := by
  simp only [gridPoly,rowPoly]

theorem grid_rec_j (i j : ℕ) :
    gridPoly i (j+3) = X*(gridPoly i j+gridPoly i (j+1)+gridPoly i (j+2)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp only [gridPoly,rowPoly]
    | 1 => simp only [gridPoly,rowPoly]
    | 2 => simp only [gridPoly,rowPoly]
    | n+3 =>
      rw [grid_rec_i,grid_rec_i,grid_rec_i,grid_rec_i]
      rw [ih n (by omega),ih (n+1) (by omega),ih (n+2) (by omega)]
      ring

def initialMode (i j : ℕ) : ℕ :=
  match i,j with
  | 0,0 => 1 | 0,1 => 1 | 0,2 => 2 | 0,3 => 2
  | 1,0 => 1 | 1,1 => 2 | 1,2 => 2 | 1,3 => 3
  | 2,0 => 2 | 2,1 => 2 | 2,2 => 3 | 2,3 => 3
  | 3,0 => 3 | 3,1 => 3 | 3,2 => 4 | 3,3 => 4
  | _,_ => 0

def initialCheck : Bool :=
  (List.range 4).all (fun i=>(List.range 4).all (fun j=>
    firstModeFast (gridList i j) (initialMode i j) &&
    (if i < 3 then decide (initialMode i j ≤ initialMode (i+1) j ∧
      initialMode (i+1) j ≤ initialMode i j+1) else true) &&
    (if j < 3 then decide (initialMode i j ≤ initialMode i (j+1) ∧
      initialMode i (j+1) ≤ initialMode i j+1) else true)))

theorem initialCheck_true : initialCheck=true := by decide +kernel

theorem initialCheck_at (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    HasMode (gridPoly i j).coeff (initialMode i j) ∧
    (i < 3 → initialMode i j ≤ initialMode (i+1) j ∧ initialMode (i+1) j ≤ initialMode i j+1) ∧
    (j < 3 → initialMode i j ≤ initialMode i (j+1) ∧ initialMode i (j+1) ≤ initialMode i j+1) := by
  have h := initialCheck_true
  unfold initialCheck at h
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true_iff] at hh
  have hm := (firstModeFast_sound hh.1.1).1
  rw [show Exact.get (gridList i j)=(gridPoly i j).coeff from funext (grid_represents i j)] at hm
  refine ⟨hm,?_,?_⟩
  · intro hi'
    simpa [hi'] using hh.1.2
  · intro hj'
    simpa [hj'] using hh.2

theorem unique_mode_of_strict (p : List ℤ) (m : ℕ)
    (hm : firstModeFast p m=true) (hnext : get p (m+1) < get p m) :
    ∀ n, HasMode (get p) n → n=m := by
  intro n hn
  obtain ⟨hm,hmf,hp⟩ := firstModeFast_sound hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt_of_ge (mode_global_max hn m)) (hmf.2 n h)
  · have hh := decreasingChain hm.2 (show m ≤ m+1 by omega) (show m+1 ≤ n by omega)
    exact (not_lt_of_ge (mode_global_max hn m)) (hh.trans_lt hnext)

theorem grid_2_9_unique (n : ℕ) (h : HasMode (gridPoly 2 9).coeff n) : n=6 := by
  rw [← show Exact.get (gridList 2 9)=(gridPoly 2 9).coeff from funext (grid_represents 2 9)] at h
  exact unique_mode_of_strict (gridList 2 9) 6 (by decide +kernel) (by decide +kernel) n h

theorem grid_3_9_unique (n : ℕ) (h : HasMode (gridPoly 3 9).coeff n) : n=8 := by
  rw [← show Exact.get (gridList 3 9)=(gridPoly 3 9).coeff from funext (grid_represents 3 9)] at h
  exact unique_mode_of_strict (gridList 3 9) 8 (by decide +kernel) (by decide +kernel) n h

theorem generic_two_axis_mode_step_fails :
    ¬ ∃ m n : ℕ, HasMode (gridPoly 2 9).coeff m ∧ HasMode (gridPoly 3 9).coeff n ∧ m ≤ n+1 ∧ n ≤ m+1 := by
  rintro ⟨m,n,hm,hn,hstep⟩
  have h1 := grid_2_9_unique m hm
  have h2 := grid_3_9_unique n hn
  omega

theorem seed_nonneg (i j : ℕ) : ∀ x∈seed i j, 0 ≤ x := by
  unfold seed
  split <;> simp_all

theorem toPoly_nonneg (p : List ℤ) (h : ∀ x∈p, 0 ≤ x) : ∀ k, 0 ≤ (toPoly p).coeff k := by
  induction p with
  | nil => simp [toPoly]
  | cons x xs ih =>
    intro k
    have hx := h x (by simp)
    have hxs := ih (fun y hy=>h y (by simp [hy]))
    cases k with
    | zero => simpa [toPoly] using hx
    | succ k =>
      rw [toPoly,coeff_add,coeff_C_succ,zero_add,mul_comm X,coeff_mul_X]
      exact hxs k

theorem rowPoly_nonneg (P Q R : Polynomial ℤ)
    (hp : ∀ k, 0 ≤ P.coeff k) (hq : ∀ k, 0 ≤ Q.coeff k) (hr : ∀ k, 0 ≤ R.coeff k) :
    ∀ n k, 0 ≤ (rowPoly P Q R n).coeff k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    match n with
    | 0 => exact hp k
    | 1 => exact hq k
    | 2 => exact hr k
    | n+3 =>
      rw [rowPoly]
      cases k with
      | zero => simp
      | succ k =>
        rw [mul_comm X,coeff_mul_X,coeff_add,coeff_add]
        exact add_nonneg (add_nonneg (ih n (by omega) k) (ih (n+1) (by omega) k)) (ih (n+2) (by omega) k)

theorem grid_nonneg (i j k : ℕ) : 0 ≤ (gridPoly i j).coeff k := by
  unfold gridPoly
  exact rowPoly_nonneg _ _ _
    (rowPoly_nonneg _ _ _ (toPoly_nonneg _ (seed_nonneg 0 0)) (toPoly_nonneg _ (seed_nonneg 0 1)) (toPoly_nonneg _ (seed_nonneg 0 2)) j)
    (rowPoly_nonneg _ _ _ (toPoly_nonneg _ (seed_nonneg 1 0)) (toPoly_nonneg _ (seed_nonneg 1 1)) (toPoly_nonneg _ (seed_nonneg 1 2)) j)
    (rowPoly_nonneg _ _ _ (toPoly_nonneg _ (seed_nonneg 2 0)) (toPoly_nonneg _ (seed_nonneg 2 1)) (toPoly_nonneg _ (seed_nonneg 2 2)) j) i k

theorem grid_2_9_hasMode : HasMode (gridPoly 2 9).coeff 6 := by
  rw [← show Exact.get (gridList 2 9)=(gridPoly 2 9).coeff from funext (grid_represents 2 9)]
  exact (firstModeFast_sound (p:=gridList 2 9) (m:=6) (by decide +kernel)).1

theorem grid_3_9_hasMode : HasMode (gridPoly 3 9).coeff 8 := by
  rw [← show Exact.get (gridList 3 9)=(gridPoly 3 9).coeff from funext (grid_represents 3 9)]
  exact (firstModeFast_sound (p:=gridList 3 9) (m:=8) (by decide +kernel)).1

#print axioms grid_rec_i
#print axioms grid_rec_j
#print axioms initialCheck_at
#print axioms generic_two_axis_mode_step_fails
#print axioms grid_nonneg
#print axioms grid_2_9_hasMode
#print axioms grid_3_9_hasMode
end ShortSpider.GenericRecurrence
