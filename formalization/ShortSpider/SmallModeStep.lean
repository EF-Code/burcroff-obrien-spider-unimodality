import ShortSpider.SmallBridge

namespace ShortSpider
open Polynomial

def UncorrectedPair (a b c A B C : ℕ) : Prop :=
  LR (uncorrected a b c).coeff (uncorrected A B C).coeff ∧
    LR (uncorrected A B C).coeff (shift (uncorrected a b c).coeff)

theorem exact_shift_one (p : List ℤ) :
    Exact.get (Exact.sh p 1)=shift (Exact.get p) := by
  funext k
  cases k with
  | zero => simp [Exact.at_sh,shift]
  | succ k => simp [Exact.at_sh,shift]

theorem pairFast_sound (a b c A B C : ℕ)
    (h : Exact.lrPairFast (Exact.uncorrectedCoeffs a b c)
      (Exact.uncorrectedCoeffs A B C) false=true) : UncorrectedPair a b c A B C := by
  unfold Exact.lrPairFast at h
  simp only [Bool.false_or,Bool.and_eq_true_iff] at h
  have hl := Exact.lrFast_sound h.1
  have hr := Exact.lrFast_sound h.2
  have hf : Exact.get (Exact.uncorrectedCoeffs a b c)=(uncorrected a b c).coeff :=
    funext (exact_uncorrected a b c)
  have hg : Exact.get (Exact.uncorrectedCoeffs A B C)=(uncorrected A B C).coeff :=
    funext (exact_uncorrected A B C)
  rw [hf,hg] at hl
  rw [exact_shift_one,hf,hg] at hr
  exact ⟨lr_of_adjacent_noHoles (uncorrected_noHoles a b c) (uncorrected_nonneg A B C) hl,
    lr_of_adjacent_noHoles (uncorrected_noHoles A B C)
      (fun i => by cases i <;> simp [shift,uncorrected_nonneg]) hr⟩

theorem uncorrected_factor_add (a b c k : ℕ) :
    uncorrected a (b+k) c=uncorrected a b c*high^k := by
  rw [uncorrected_factor a (b+k) c,uncorrected_factor a b c,pow_add,mul_assoc]

theorem uncorrected_pair_lift {a b c A B C : ℕ}
    (h : UncorrectedPair a b c A B C) (k : ℕ) :
    UncorrectedPair a (b+k) c A (B+k) C := by
  have hl := lr_mul_pow_bit h.1 (w:=2) (by norm_num) k
  have hshift : LR (uncorrected A B C).coeff ((uncorrected a b c)*X).coeff := by
    rw [coeff_shift]; exact h.2
  have hr := lr_mul_pow_bit hshift (w:=2) (by norm_num) k
  have he : (uncorrected a b c*X)*(1+Polynomial.C 2*X)^k =
      (uncorrected a b c*(1+Polynomial.C 2*X)^k)*X := by ring
  rw [he,coeff_shift] at hr
  unfold UncorrectedPair
  rw [uncorrected_factor_add,uncorrected_factor_add,high,show (2:Polynomial ℤ)=Polynomial.C 2 by norm_num]
  exact ⟨hl,hr⟩

theorem baseFast_add1_pair {a c : ℕ} (h : Exact.baseCaseFast a c=true) :
    UncorrectedPair a 0 c (a+1) 0 c := by
  unfold Exact.baseCaseFast at h
  simp only [Bool.and_eq_true_iff] at h
  exact pairFast_sound a 0 c (a+1) 0 c h.1.1.2

theorem baseFast_extend1_pair {a c : ℕ} (h : Exact.baseCaseFast a c=true)
    (ha : 0 < a) (he : ¬ (c=0 ∧ (a=3 ∨ a=4))) :
    UncorrectedPair a 0 c (a-1) 1 c := by
  unfold Exact.baseCaseFast at h
  simp only [Bool.and_eq_true_iff] at h
  have hh := h.1.2
  rw [if_pos ha,show decide (c=0 ∧ (a=3 ∨ a=4))=false by simp [he]] at hh
  exact pairFast_sound a 0 c (a-1) 1 c hh

theorem baseFast_extend2_pair {a c : ℕ} (h : Exact.baseCaseFast a c=true) :
    UncorrectedPair a 1 c a 0 (c+1) := by
  unfold Exact.baseCaseFast at h
  simp only [Bool.and_eq_true_iff] at h
  exact pairFast_sound a 1 c a 0 (c+1) h.2

theorem uncorrected_hasMode_of_bridge (hbridge : Exact.bridgeFast 540=true) (a b c : ℕ) :
    ∃ p, HasMode (uncorrected a b c).coeff p := by
  by_cases hs : 539 ≤ a+c
  · exact uncorrected_unimodal_large a b c hs
  · exact uncorrected_unimodal_from_base a b c
      (baseFast_hasMode a c ((Exact.bridgeFast_sound hbridge).1 a c (by omega)))

theorem firstMode_agrees_uncorrected (a b c p q : ℕ)
    (hcase : a≠0 ∨ c+3 ≤ b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (uncorrected a b c).coeff q) : p=q := by
  by_cases ha : a=0
  · subst a
    have hb := hcase.resolve_left (by simp)
    let U := (2*(b+2*c)+1)/3+1
    have hpU : p ≤ U := by simpa [U] using (actual_firstMode_band 0 b c p hp).2
    have hsuf : ∀ i, U ≤ i → (uncorrected 0 b c).coeff (i+1) ≤ (uncorrected 0 b c).coeff i := by
      intro i hi
      have hh := uncorrected_suffix 0 b c (i-1) (by dsimp [U] at hi; omega)
      simpa [show i-1+1=i by dsimp [U] at hi; omega,
        show i-1+2=i+1 by dsimp [U] at hi; omega] using hh
    have hqU : q ≤ U := by
      by_contra hn
      exact (not_lt_of_ge (decreasingChain hsuf le_rfl (by omega))) (hq.2 U (by omega))
    have hpEq := correction_agrees_prefix b c p hpU hb
    have hqEq := correction_agrees_prefix b c q hqU hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := hq.2 p h
      rw [← hpEq,← hqEq] at hh
      exact (not_lt_of_ge (hp.1 q)) hh
    · have hh := hp.2 q h
      rw [hpEq,hqEq] at hh
      exact (not_lt_of_ge (hq.1 p)) hh
  · rw [actual_eq_uncorrected a b c ha] at hp
    exact firstMode_unique hp hq

theorem small_step_via_lr (hbridge : Exact.bridgeFast 540=true)
    (a b c A B C p q : ℕ) (hpair : UncorrectedPair a b c A B C)
    (hcase : a≠0 ∨ c+3 ≤ b) (hcase' : A≠0 ∨ C+3 ≤ B)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  obtain ⟨u,hu⟩ := uncorrected_hasMode_of_bridge hbridge a b c
  obtain ⟨v,hv⟩ := uncorrected_hasMode_of_bridge hbridge A B C
  obtain ⟨i,hi⟩ := firstMode_exists hu
  obtain ⟨j,hj⟩ := firstMode_exists hv
  have he := firstMode_agrees_uncorrected a b c p i hcase hp hi
  have he' := firstMode_agrees_uncorrected A B C q j hcase' hq hj
  rw [he,he']
  have hip : 0 < (uncorrected a b c).coeff i :=
    (uncorrected_positive a b c 0 (by omega)).trans_le (hi.1 0)
  have hjp : 0 < (uncorrected A B C).coeff j :=
    (uncorrected_positive A B C 0 (by omega)).trans_le (hj.1 0)
  exact lr_mode_sandwich hi hj (uncorrected_nonneg _ _ _) (uncorrected_nonneg _ _ _) hip hjp hpair.1 hpair.2

theorem correctedFast_step (a b c A B C p q : ℕ)
    (h : Exact.correctedPairFast (Exact.spiderCoeffs a b c) (Exact.spiderCoeffs A B C)=true)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly A B C).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  obtain ⟨i,j,_,_,hi,hj,hstep⟩ := Exact.correctedPairFast_sound h
  have he : Exact.get (Exact.spiderCoeffs a b c)=(omissionPoly a b c).coeff :=
    funext (Exact.represents_spider a b c)
  have he' : Exact.get (Exact.spiderCoeffs A B C)=(omissionPoly A B C).coeff :=
    funext (Exact.represents_spider A B C)
  rw [he] at hi
  rw [he'] at hj
  rw [firstMode_unique hp hi,firstMode_unique hq hj]
  exact hstep

theorem small_step_add1 (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ) (hs : a+c < 540)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hsmall : a=0 ∧ b < c+5
  · obtain ⟨rfl,hb⟩ := hsmall
    have hh := (Exact.bridgeFast_sound hbridge).2 b c (by omega) hb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    exact correctedFast_step 0 b c 1 b c p q hh.1.1 hp hq
  · have hbase := baseFast_add1_pair ((Exact.bridgeFast_sound hbridge).1 a c hs)
    have hlift := uncorrected_pair_lift hbase b
    simp only [zero_add] at hlift
    exact small_step_via_lr hbridge a b c (a+1) b c p q hlift
      (by omega) (by omega) hp hq

theorem small_step_extend1_nonexception (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ) (hs : a+c < 540) (ha : 0 < a)
    (he : ¬ (c=0 ∧ (a=3 ∨ a=4)))
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hsmall : a=1 ∧ b < c+5
  · obtain ⟨rfl,hb⟩ := hsmall
    have hh := (Exact.bridgeFast_sound hbridge).2 b c (by omega) hb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    exact correctedFast_step 1 b c 0 (b+1) c p q hh.1.2 hp hq
  · have hbase := baseFast_extend1_pair ((Exact.bridgeFast_sound hbridge).1 a c hs) ha he
    have hlift := uncorrected_pair_lift hbase b
    simp only [zero_add,show 1+b=b+1 by omega] at hlift
    exact small_step_via_lr hbridge a b c (a-1) (b+1) c p q hlift
      (Or.inl (by omega)) (by omega) hp hq

theorem small_step_extend2 (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ) (hs : a+c < 540) (hb : 0 < b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hsmall : a=0 ∧ b < c+5
  · obtain ⟨rfl,hbb⟩ := hsmall
    have hh := (Exact.bridgeFast_sound hbridge).2 b c (by omega) hbb
    unfold Exact.correctionCaseFast at hh
    simp only [Bool.and_eq_true_iff] at hh
    have h := hh.2
    rw [if_pos hb] at h
    exact correctedFast_step 0 b c 0 (b-1) (c+1) p q h hp hq
  · have hbase := baseFast_extend2_pair ((Exact.bridgeFast_sound hbridge).1 a c hs)
    have hlift := uncorrected_pair_lift hbase (b-1)
    simp only [zero_add,show 1+(b-1)=b by omega] at hlift
    exact small_step_via_lr hbridge a b c a (b-1) (c+1) p q hlift
      (by omega) (by omega) hp hq

end ShortSpider
