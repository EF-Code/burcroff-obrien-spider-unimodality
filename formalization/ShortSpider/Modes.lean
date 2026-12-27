import ShortSpider.Formula

namespace ShortSpider

section OrderedSequence

variable {R : Type*} [LinearOrder R]

/-- Unimodality on all natural ranks. -/
def HasMode (f : ℕ → R) (m : ℕ) : Prop :=
  (∀ k < m, f k ≤ f (k+1)) ∧ (∀ k, m ≤ k → f (k+1) ≤ f k)

/-- Earliest index attaining the global maximum. -/
def FirstMode (f : ℕ → R) (m : ℕ) : Prop :=
  (∀ k, f k ≤ f m) ∧ (∀ k < m, f k < f m)

theorem increasingChain {f : ℕ → R} {m i j : ℕ}
    (h : ∀ k < m, f k ≤ f (k+1)) (hij : i ≤ j) (hjm : j ≤ m) :
    f i ≤ f j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    · exact le_trans (ih (by omega) (by omega)) (h j (by omega))

theorem decreasingChain {f : ℕ → R} {m i j : ℕ}
    (h : ∀ k, m ≤ k → f (k+1) ≤ f k) (hmi : m ≤ i) (hij : i ≤ j) :
    f j ≤ f i := by
  induction j with
  | zero =>
    have : i=0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    · exact le_trans (h j (by omega)) (ih (by omega))

theorem mode_global_max {f : ℕ → R} {m : ℕ} (h : HasMode f m) :
    ∀ k, f k ≤ f m := by
  intro k
  by_cases hkm : k ≤ m
  · exact increasingChain h.1 hkm le_rfl
  · exact decreasingChain h.2 le_rfl (by omega)

theorem firstMode_unique {f : ℕ → R} {m n : ℕ}
    (hm : FirstMode f m) (hn : FirstMode f n) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hm.1 n)) (hn.2 m h)
  · exact (not_lt_of_ge (hn.1 m)) (hm.2 n h)

theorem firstMode_exists {f : ℕ → R} {m : ℕ} (h : HasMode f m) :
    ∃ p, FirstMode f p := by
  classical
  have hex : ∃ p, f p = f m := ⟨m,rfl⟩
  let p := Nat.find hex
  have hp : f p = f m := Nat.find_spec hex
  refine ⟨p, ?_, ?_⟩
  · intro k
    rw [hp]
    exact mode_global_max h k
  · intro k hk
    have hne : f k ≠ f m := Nat.find_min hex hk
    rw [hp]
    exact lt_of_le_of_ne (mode_global_max h k) hne

theorem firstMode_hasMode {f : ℕ → R} {m p : ℕ}
    (hm : HasMode f m) (hp : FirstMode f p) : HasMode f p := by
  have hpm : p ≤ m := by
    by_contra h
    exact (not_lt_of_ge (mode_global_max hm p)) (hp.2 m (by omega))
  constructor
  · intro k hk
    exact hm.1 k (by omega)
  · intro k hk
    by_cases hmk : m ≤ k
    · exact hm.2 k hmk
    · have h1 : f p ≤ f k := increasingChain hm.1 hk (by omega)
      exact (hp.1 (k+1)).trans h1

/-- Weak unimodality transports through an index reversal with trailing
zero padding, for any nonnegative sequence on a finite interval. -/
def reverseSeq [Zero R] (n : ℕ) (f : ℕ → R) : ℕ → R :=
  fun k => if k ≤ n then f (n-k) else 0

theorem mode_reverse [Zero R] {f : ℕ → R} {n m : ℕ}
    (hn : ∀ k, 0 ≤ f k) (hmn : m ≤ n) (hm : HasMode f m) :
    HasMode (reverseSeq n f) (n-m) := by
  constructor
  · intro k hk
    have hk₁ : k ≤ n := by omega
    have hk₂ : k+1 ≤ n := by omega
    simp only [reverseSeq, if_pos hk₁, if_pos hk₂]
    have hidx : n-k = (n-(k+1))+1 := by omega
    rw [hidx]
    exact hm.2 _ (by omega)
  · intro k hk
    by_cases hkn : k+1 ≤ n
    · have hk₁ : k ≤ n := by omega
      simp only [reverseSeq, if_pos hk₁, if_pos hkn]
      have hidx : n-k = (n-(k+1))+1 := by omega
      rw [hidx]
      exact hm.1 _ (by omega)
    · by_cases hk₁ : k ≤ n
      · simp only [reverseSeq, if_neg hkn, if_pos hk₁]
        exact hn _
      · simp only [reverseSeq, if_neg hkn, if_neg hk₁, le_refl]

end OrderedSequence

/-- Global likelihood-ratio order, stated without division and valid
even at zero-support endpoints. -/
def LR (f g : ℕ → ℤ) : Prop :=
  ∀ i j, i ≤ j → f j * g i ≤ f i * g j

theorem lr_firstMode {f g : ℕ → ℤ} {m n : ℕ}
    (h : LR f g) (hf : FirstMode f m) (hg : FirstMode g n)
    (hfpos : 0 < f m) (hgpos : 0 < g n) (hnf : ∀ k, 0 ≤ f k) :
    m ≤ n := by
  by_contra hn
  have hnm : n < m := by omega
  have h1 : f n * g m ≤ f n * g n :=
    mul_le_mul_of_nonneg_left (hg.1 m) (hnf n)
  have h2 : f n * g n < f m * g n :=
    mul_lt_mul_of_pos_right (hf.2 n hnm) hgpos
  exact (not_lt_of_ge (h n m hnm.le)) (h1.trans_lt h2)

def shift (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f n

theorem shift_firstMode {f : ℕ → ℤ} {m : ℕ}
    (hm : FirstMode f m) (hpos : 0 < f m) : FirstMode (shift f) (m+1) := by
  constructor
  · rintro (_ | k)
    · exact hpos.le
    · exact hm.1 k
  · rintro (_ | k) hk
    · exact hpos
    · exact hm.2 k (by omega)

/-- A two-sided global LR sandwich transports the earliest mode by at
most one position. All positivity assumptions are explicit. -/
theorem lr_mode_sandwich {f g : ℕ → ℤ} {m n : ℕ}
    (hf : FirstMode f m) (hg : FirstMode g n)
    (hnf : ∀ k, 0 ≤ f k) (hng : ∀ k, 0 ≤ g k)
    (hfp : 0 < f m) (hgp : 0 < g n)
    (hl : LR f g) (hr : LR g (shift f)) :
    m ≤ n ∧ n ≤ m+1 := by
  constructor
  · exact lr_firstMode hl hf hg hfp hgp hnf
  · exact lr_firstMode hr hg (shift_firstMode hf hfp) hgp hfp hng

/-- Adjacent-rank LR implies global LR when both sequences are positive
on the whole interval concerned; this is the exact cross-product
transitivity used in the finite bridge's positive-support interior. -/
theorem lr_adjacent_to_pair {f g : ℕ → ℤ} {i j : ℕ}
    (hij : i ≤ j)
    (hp : ∀ k, i ≤ k → k ≤ j → 0 < f k)
    (h : ∀ k, i ≤ k → k < j → f (k+1)*g k ≤ f k*g (k+1)) :
    f j * g i ≤ f i * g j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    · have hij' : i ≤ j := by omega
      have h₁ := ih hij' (fun k hk hk' => hp k hk (by omega))
        (fun k hik hkj => h k hik (by omega))
      have h₂ := h j hij' (by omega)
      have hj : 0 < f j := hp j hij' (by omega)
      have hfi : 0 < f i := hp i le_rfl (by omega)
      have hfj : 0 < f (j+1) := hp (j+1) hij le_rfl
      have h₃ := mul_le_mul_of_nonneg_left h₁ hfj.le
      have h₄ := mul_le_mul_of_nonneg_left h₂ hfi.le
      have ht : f j*(f (j+1)*g i) ≤ f j*(f i*g (j+1)) := by
        calc
          _ = f (j+1)*(f j*g i) := by ring
          _ ≤ f (j+1)*(f i*g j) := h₃
          _ = f i*(f (j+1)*g j) := by ring
          _ ≤ f i*(f j*g (j+1)) := h₄
          _ = _ := by ring
      exact le_of_mul_le_mul_left ht hj

end ShortSpider
