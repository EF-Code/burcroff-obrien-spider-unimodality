import ShortSpider.FiniteChecks

namespace ShortSpider.Exact

@[simp] theorem get_cons_zero (x : ℤ) (p : List ℤ) : get (x::p) 0 = x := rfl
@[simp] theorem get_cons_succ (x : ℤ) (p : List ℤ) (k : ℕ) :
    get (x::p) (k+1) = get p k := rfl
@[simp] theorem get_nil (k : ℕ) : get [] k = 0 := by cases k <;> rfl

/-- Streaming local checks avoid the quadratic index lookup of the initial
specification. Their soundness uses only structural induction. -/
def lcScan : List ℤ → Bool
  | x::y::z::xs => decide (x*z ≤ y^2) && lcScan (y::z::xs)
  | _ => true

theorem lcScan_sound (p : List ℤ) (h : lcScan p = true) :
    ∀ k, get p k*get p (k+2) ≤ get p (k+1)^2 := by
  induction p with
  | nil => intro k; simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro k
      cases k <;> simp
    | cons y ys =>
      cases ys with
      | nil =>
        intro k
        cases k with
        | zero => simp; positivity
        | succ k => cases k <;> simp
      | cons z zs =>
        have hh : decide (x*z≤y^2) = true ∧ lcScan (y::z::zs)=true :=
          Bool.and_eq_true_iff.mp h
        intro k
        cases k with
        | zero => simpa using of_decide_eq_true hh.1
        | succ k => simpa only [get_cons_succ] using ih hh.2 k

def lrScan : List ℤ → List ℤ → Bool
  | x::x'::xs, y::y'::ys => decide (x'*y≤x*y') && lrScan (x'::xs) (y'::ys)
  | _,_ => true

theorem lrScan_sound (p q : List ℤ) (hlen : p.length=q.length)
    (h : lrScan p q = true) : ∀ k, get p (k+1)*get q k≤get p k*get q (k+1) := by
  induction p generalizing q with
  | nil =>
    have hq : q=[] := by simpa using hlen.symm
    subst q
    simp
  | cons x xs ih =>
    cases q with
    | nil => simp at hlen
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          intro k
          cases k <;> simp
        | cons y' ys' => simp at hlen
      | cons x' xs' =>
        cases ys with
        | nil => simp at hlen
        | cons y' ys' =>
          have hh : decide (x'*y≤x*y')=true ∧ lrScan (x'::xs') (y'::ys')=true :=
            Bool.and_eq_true_iff.mp h
          intro k
          cases k with
          | zero => simpa using of_decide_eq_true hh.1
          | succ k =>
            simpa only [get_cons_succ] using ih (y'::ys') (by simpa using hlen) hh.2 k

def lrFast (p q : List ℤ) : Bool :=
  lrScan (pad p (q.length-p.length)) (pad q (p.length-q.length))

theorem lrFast_sound {p q : List ℤ} (h : lrFast p q = true) :
    ∀ k, get p (k+1)*get q k≤get p k*get q (k+1) := by
  simpa only [at_pad] using
    lrScan_sound _ _ (by simp only [length_pad]; omega) h

/-- Check the transition at each rank, including the transition to zero
beyond the stored coefficient list. -/
def modeScan : List ℤ → ℕ → Bool
  | [],_ => true
  | [x],m => if m=0 then decide (0≤x) else decide (x≤0)
  | x::y::xs,m =>
      (if m=0 then decide (y≤x) else decide (x≤y)) && modeScan (y::xs) (m-1)

theorem modeScan_sound (p : List ℤ) (m : ℕ) (h : modeScan p m = true) :
    HasMode (get p) m := by
  induction p generalizing m with
  | nil => constructor <;> intros <;> simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      constructor
      · intro k hk
        cases k with
        | zero =>
          have hm : m≠0 := by omega
          simpa [modeScan,hm] using h
        | succ k => simp
      · intro k hk
        cases k with
        | zero =>
          have hm : m=0 := by omega
          simpa [modeScan,hm] using h
        | succ k => simp
    | cons y ys =>
      have hh : (if m=0 then decide (y≤x) else decide (x≤y))=true ∧
          modeScan (y::ys) (m-1)=true := Bool.and_eq_true_iff.mp h
      have hi := ih (m-1) hh.2
      constructor
      · intro k hk
        cases k with
        | zero => simpa [show m≠0 by omega] using hh.1
        | succ k => simpa only [get_cons_succ] using hi.1 k (by omega)
      · intro k hk
        cases k with
        | zero => simpa [show m=0 by omega] using hh.1
        | succ k => simpa only [get_cons_succ] using hi.2 k (by omega)

/-- Selection and verified shape are deliberately separated. Only the
modeScan certificate, positive maximum, and one strict entrance comparison
are needed to certify the earliest mode. -/
def candidateFast (p : List ℤ) : ℕ :=
  (((p.foldl (fun (state : ℕ × ℕ × ℤ) x =>
      if state.2.2 < x then (state.1+1,state.1,x)
      else (state.1+1,state.2.1,state.2.2)) (0,0,0))).2.1)

theorem firstMode_of_entrance {f : ℕ → ℤ} {m : ℕ}
    (hm : HasMode f m) (he : m=0 ∨ f (m-1)<f m) : FirstMode f m := by
  refine ⟨mode_global_max hm,?_⟩
  intro k hk
  rcases he with rfl | he
  · omega
  · exact (increasingChain hm.1 (show k≤m-1 by omega) (by omega)).trans_lt he

def firstModeFast (p : List ℤ) (m : ℕ) : Bool :=
  modeScan p m && decide (0<get p m ∧ (m=0 ∨ get p (m-1)<get p m))

theorem firstModeFast_sound {p : List ℤ} {m : ℕ}
    (h : firstModeFast p m=true) : HasMode (get p) m ∧ FirstMode (get p) m ∧ 0<get p m := by
  unfold firstModeFast at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,he⟩ := of_decide_eq_true h₂
  have hm := modeScan_sound p m h₁
  exact ⟨hm,firstMode_of_entrance hm he,hp⟩

def correctedPairFast (p q : List ℤ) : Bool :=
  let i := candidateFast p
  let j := candidateFast q
  firstModeFast p i && firstModeFast q j && decide (i ≤ j ∧ j ≤ i+1)

theorem correctedPairFast_sound {p q : List ℤ} (h : correctedPairFast p q=true) :
    ∃ i j, HasMode (get p) i ∧ HasMode (get q) j ∧ FirstMode (get p) i ∧
      FirstMode (get q) j ∧ i ≤ j ∧ j ≤ i+1 := by
  unfold correctedPairFast at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  rcases h with ⟨⟨hp,hq⟩,hstep⟩
  exact ⟨_,_,(firstModeFast_sound hp).1,(firstModeFast_sound hq).1,
    (firstModeFast_sound hp).2.1,(firstModeFast_sound hq).2.1,hstep⟩

def lrPairFast (p q : List ℤ) (exceptional : Bool) : Bool :=
  (exceptional || lrFast p q) && lrFast q (sh p 1)

def baseCaseFast (a c : ℕ) : Bool :=
  let f := uncorrectedCoeffs a 0 c
  lcScan f &&
  lrPairFast f (uncorrectedCoeffs (a+1) 0 c) false &&
  (if a>0 then lrPairFast f (uncorrectedCoeffs (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairFast (uncorrectedCoeffs a 1 c) (uncorrectedCoeffs a 0 (c+1)) false

def correctionCaseFast (b c : ℕ) : Bool :=
  correctedPairFast (spiderCoeffs 0 b c) (spiderCoeffs 1 b c) &&
  correctedPairFast (spiderCoeffs 1 b c) (spiderCoeffs 0 (b+1) c) &&
  (if b>0 then correctedPairFast (spiderCoeffs 0 b c) (spiderCoeffs 0 (b-1) (c+1))
    else true)

def rowFast (bound c : ℕ) : Bool :=
  (List.range (bound-c)).all (fun a => baseCaseFast a c) &&
  (List.range (c+5)).all (fun b => correctionCaseFast b c)

def bridgeFast (bound : ℕ) : Bool :=
  (List.range bound).all (fun c => rowFast bound c)

theorem bridgeFast_sound {bound : ℕ} (h : bridgeFast bound = true) :
    (∀ a c, a+c<bound → baseCaseFast a c = true) ∧
    (∀ b c, c<bound → b<c+5 → correctionCaseFast b c = true) := by
  unfold bridgeFast at h
  constructor
  · intro a c hac
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
    unfold rowFast at hr
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).1 a (List.mem_range.mpr (by omega))
  · intro b c hc hb
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr hc)
    unfold rowFast at hr
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).2 b (List.mem_range.mpr hb)

end ShortSpider.Exact
