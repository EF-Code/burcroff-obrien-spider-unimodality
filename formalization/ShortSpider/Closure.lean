import ShortSpider.Modes

namespace ShortSpider

/-- A central positive log-concavity interval, together with monotone
prefix and suffix, proves unimodality. No log-concavity assumption is
needed outside that interval. -/
theorem centralLogConcavity_hasMode (f : ℕ → ℝ) (L U : ℕ)
    (hLU : L≤U)
    (hprefix : ∀ k<L, f k≤f (k+1))
    (hsuffix : ∀ k, U≤k → f (k+1)≤f k)
    (hpositive : ∀ k, L≤k → k≤U → 0<f k)
    (hLC : ∀ k, L≤k → k+1<U → f k*f (k+2)≤f (k+1)^2) :
    ∃ p, L≤p ∧ p≤U ∧ HasMode f p := by
  classical
  let pred := fun k : ℕ => L≤k ∧ f (k+1)≤f k
  have hex : ∃ k, pred k := ⟨U,hLU,hsuffix U le_rfl⟩
  let p := Nat.find hex
  have hp : L≤p ∧ f (p+1)≤f p := Nat.find_spec hex
  have hpU : p≤U := Nat.find_min' hex ⟨hLU,hsuffix U le_rfl⟩
  refine ⟨p,hp.1,hpU,?_,?_⟩
  · intro k hk
    by_cases hkL : k<L
    · exact hprefix k hkL
    · by_contra h
      exact Nat.find_min hex hk ⟨by omega,le_of_not_ge h⟩
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hp.2
    | succ k hk ih =>
      by_cases hU : U≤k+1
      · exact hsuffix (k+1) hU
      · have hL : L≤k := hp.1.trans hk
        have hkU : k≤U := by omega
        have hLC' := hLC k hL (by omega)
        have h0 : 0<f k := hpositive _ hL hkU
        have h1 : 0<f (k+1) := hpositive _ (by omega) (by omega)
        have hsq : f (k+1)^2≤f k*f (k+1) := by
          simpa [pow_two] using mul_le_mul_of_nonneg_right ih h1.le
        exact le_of_mul_le_mul_left (hLC'.trans hsq) h0

/-- Two strict adjacent comparisons bound every compatible mode in
{p,p+1}; this is the actual final mode-step logic of the large-s proof. -/
theorem strict_adjacent_mode_step {R : Type*} [LinearOrder R] {g : ℕ → R}
    {p q : ℕ} (hp : 0<p) (hq : HasMode g q)
    (hleft : g (p-1)<g p) (hright : g (p+2)<g (p+1)) :
    p≤q ∧ q≤p+1 := by
  constructor
  · by_contra h
    have hd := hq.2 (p-1) (by omega : q≤p-1)
    have he : p-1+1=p := by omega
    rw [he] at hd
    exact (not_lt_of_ge hd) hleft
  · by_contra h
    have hi := hq.1 (p+1) (by omega : p+1<q)
    exact (not_lt_of_ge hi) hright

end ShortSpider
