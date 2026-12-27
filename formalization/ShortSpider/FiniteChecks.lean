import ShortSpider.ExactCoeffs

namespace ShortSpider.Exact

/-- All finite checks are boolean programs, with their mathematical
soundness lemmas proved separately. No native_decide is used. -/
def nonnegativeCheck (p : List ℤ) : Bool :=
  (List.range p.length).all fun k => decide (0 ≤ get p k)

theorem nonnegativeCheck_sound {p : List ℤ} (h : nonnegativeCheck p = true) :
    ∀ k, 0 ≤ get p k := by
  intro k
  by_cases hk : k < p.length
  · unfold nonnegativeCheck at h
    exact of_decide_eq_true ((List.all_eq_true.mp h) k (List.mem_range.mpr hk))
  · rw [at_zero_of_ge (Nat.le_of_not_gt hk)]

def lcCheck (p : List ℤ) : Bool :=
  (List.range p.length).all fun k => decide (get p k * get p (k+2) ≤ get p (k+1)^2)

theorem lcCheck_sound {p : List ℤ} (h : lcCheck p = true) :
    ∀ k, get p k * get p (k+2) ≤ get p (k+1)^2 := by
  intro k
  by_cases hk : k < p.length
  · unfold lcCheck at h
    exact of_decide_eq_true ((List.all_eq_true.mp h) k (List.mem_range.mpr hk))
  · rw [at_zero_of_ge (by omega : p.length ≤ k),
      at_zero_of_ge (by omega : p.length ≤ k+1),
      at_zero_of_ge (by omega : p.length ≤ k+2)]
    norm_num

/-- Adjacent cross-product LR comparisons, padded with zeros. -/
def lrCheck (p q : List ℤ) : Bool :=
  (List.range (max p.length q.length)).all fun k =>
    decide (get p (k+1)*get q k ≤ get p k*get q (k+1))

theorem lrCheck_sound {p q : List ℤ} (h : lrCheck p q = true) :
    ∀ k, get p (k+1)*get q k ≤ get p k*get q (k+1) := by
  intro k
  by_cases hk : k < max p.length q.length
  · unfold lrCheck at h
    exact of_decide_eq_true ((List.all_eq_true.mp h) k (List.mem_range.mpr hk))
  · have hp : p.length ≤ k := (le_max_left _ _).trans (Nat.le_of_not_gt hk)
    have hq : q.length ≤ k := (le_max_right _ _).trans (Nat.le_of_not_gt hk)
    rw [at_zero_of_ge hp,at_zero_of_ge hq,at_zero_of_ge (by omega : p.length≤k+1),
      at_zero_of_ge (by omega : q.length≤k+1)]

def modeCheck (p : List ℤ) (m : ℕ) : Bool :=
  (List.range p.length).all fun k =>
    if k<m then decide (get p k≤get p (k+1)) else decide (get p (k+1)≤get p k)

theorem modeCheck_sound {p : List ℤ} {m : ℕ} (h : modeCheck p m = true) :
    HasMode (get p) m := by
  unfold modeCheck at h
  constructor
  · intro k hk
    by_cases hlen : k<p.length
    · have hh := (List.all_eq_true.mp h) k (List.mem_range.mpr hlen)
      rw [if_pos hk] at hh
      exact of_decide_eq_true hh
    · rw [at_zero_of_ge (by omega : p.length≤k),at_zero_of_ge (by omega : p.length≤k+1)]
  · intro k hk
    by_cases hlen : k<p.length
    · have hh := (List.all_eq_true.mp h) k (List.mem_range.mpr hlen)
      rw [if_neg (by omega : ¬ k<m)] at hh
      exact of_decide_eq_true hh
    · rw [at_zero_of_ge (by omega : p.length≤k),at_zero_of_ge (by omega : p.length≤k+1)]

/-- First maximum candidate, computed by scanning in increasing order and
changing the index only on strict improvement. Soundness is not assumed:
the independent firstModeCheck verifies this candidate. -/
def modeCandidate (p : List ℤ) : ℕ :=
  (List.range p.length).foldl (fun i k => if get p i<get p k then k else i) 0

def firstModeCheck (p : List ℤ) (m : ℕ) : Bool :=
  decide (m<p.length ∧ 0<get p m) &&
  (List.range p.length).all fun k =>
    decide (get p k≤get p m ∧ (k<m→get p k<get p m))

theorem firstModeCheck_sound {p : List ℤ} {m : ℕ} (h : firstModeCheck p m = true) :
    FirstMode (get p) m ∧ 0 < get p m := by
  unfold firstModeCheck at h
  have h₁ := Bool.and_eq_true_iff.mp h
  obtain ⟨hm,hpos⟩ := of_decide_eq_true h₁.1
  refine ⟨⟨?_,?_⟩,hpos⟩
  · intro k
    by_cases hk : k<p.length
    · exact (of_decide_eq_true (List.all_eq_true.mp h₁.2 k (List.mem_range.mpr hk))).1
    · rw [at_zero_of_ge (by omega : p.length≤k)]
      exact hpos.le
  · intro k hk
    have hk' : k<p.length := by omega
    exact (of_decide_eq_true (List.all_eq_true.mp h₁.2 k (List.mem_range.mpr hk'))).2 hk

def lrPairCheck (p q : List ℤ) (exceptional : Bool) : Bool :=
  (exceptional || lrCheck p q) && lrCheck q (sh p 1)

def correctedPairCheck (p q : List ℤ) : Bool :=
  let i := modeCandidate p
  let j := modeCandidate q
  modeCheck p i && modeCheck q j &&
  firstModeCheck p i && firstModeCheck q j && decide (i ≤ j ∧ j ≤ i + 1)

theorem correctedPairCheck_sound {p q : List ℤ} (h : correctedPairCheck p q = true) :
    ∃ i j, HasMode (get p) i ∧ HasMode (get q) j ∧ FirstMode (get p) i ∧
      FirstMode (get q) j ∧ i ≤ j ∧ j ≤ i + 1 := by
  unfold correctedPairCheck at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hp,hq⟩,hfp⟩,hfq⟩,hstep⟩
  exact ⟨_,_,modeCheck_sound hp,modeCheck_sound hq,
    (firstModeCheck_sound hfp).1,(firstModeCheck_sound hfq).1,hstep⟩

/-- Arithmetic finite bridge matching the standalone manuscript's base tests.
The only lower-LR exceptions are explicitly flagged, not asserted. -/
def baseCaseCheck (a c : ℕ) : Bool :=
  let f := uncorrectedCoeffs a 0 c
  lcCheck f &&
  lrPairCheck f (uncorrectedCoeffs (a+1) 0 c) false &&
  (if a>0 then lrPairCheck f (uncorrectedCoeffs (a-1) 1 c)
    (decide (c=0 ∧ (a=3 ∨ a=4))) else true) &&
  lrPairCheck (uncorrectedCoeffs a 1 c) (uncorrectedCoeffs a 0 (c+1)) false

def correctionCaseCheck (b c : ℕ) : Bool :=
  correctedPairCheck (spiderCoeffs 0 b c) (spiderCoeffs 1 b c) &&
  correctedPairCheck (spiderCoeffs 1 b c) (spiderCoeffs 0 (b+1) c) &&
  (if b>0 then correctedPairCheck (spiderCoeffs 0 b c) (spiderCoeffs 0 (b-1) (c+1))
    else true)

def rowCheck (bound c : ℕ) : Bool :=
  (List.range (bound-c)).all (fun a => baseCaseCheck a c) &&
  (List.range (c+5)).all (fun b => correctionCaseCheck b c)

def bridgeCheck (bound : ℕ) : Bool :=
  (List.range bound).all (fun c => rowCheck bound c)

/-- Verified logical interpretation of the finite checker. A proof of
`bridgeCheck 540 = true` is still required; external receipts are not used. -/
theorem bridgeCheck_sound {bound : ℕ} (h : bridgeCheck bound = true) :
    (∀ a c, a+c<bound → baseCaseCheck a c = true) ∧
    (∀ b c, c<bound → b<c+5 → correctionCaseCheck b c = true) := by
  unfold bridgeCheck at h
  constructor
  · intro a c hac
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
    unfold rowCheck at hr
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).1 a (List.mem_range.mpr (by omega))
  · intro b c hc hb
    have hr := List.all_eq_true.mp h c (List.mem_range.mpr hc)
    unfold rowCheck at hr
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).2 b (List.mem_range.mpr hb)

end ShortSpider.Exact
