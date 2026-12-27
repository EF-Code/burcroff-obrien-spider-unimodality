import ShortSpider.GraphAssembly
import ShortSpider.FastChecks

namespace ShortSpider
open Polynomial

theorem uncorrected_coeff_succ (a b c i : ℕ) :
    (uncorrected a b c).coeff (i+1)=(reference a b c).coeff (i+1)+(switched b c).coeff i := by
  unfold uncorrected
  rw [coeff_add,mul_comm X,coeff_mul_X]

theorem uncorrected_positive (a b c i : ℕ) (hi : i ≤ a+b+2*c) :
    0 < (uncorrected a b c).coeff i := by
  cases i with
  | zero => simpa [uncorrected] using reference_positive a b c 0 (by omega)
  | succ i =>
    rw [uncorrected_coeff_succ]
    linarith [reference_positive a b c (i+1) hi,switched_nonneg b c i]

theorem uncorrected_zero_above (a b c i : ℕ) (hi : a+b+2*c+1 < i) :
    (uncorrected a b c).coeff i=0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [uncorrected_coeff_succ,rankBounds_zero_above (reference_rankBounds a b c) (by omega)]
    have h := switched_le_reference a b c i
    rw [rankBounds_zero_above (reference_rankBounds a b c) (by omega)] at h
    exact zero_add _ |>.trans (le_antisymm h (switched_nonneg b c i))

theorem uncorrected_noHoles (a b c : ℕ) : NoHoles (uncorrected a b c).coeff := by
  refine ⟨uncorrected_nonneg a b c,uncorrected_positive a b c 0 (by omega),?_⟩
  intro i j hij hz
  have hi : a+b+2*c < i := by
    by_contra hn
    exact (ne_of_gt (uncorrected_positive a b c i (by omega))) hz
  by_cases he : i=j
  · simpa [← he] using hz
  · exact uncorrected_zero_above a b c j (by omega)

theorem lr_of_adjacent_noHoles {f g : ℕ→ℤ} (hf : NoHoles f)
    (hg : ∀ i, 0 ≤ g i) (h : ∀ k, f (k+1)*g k ≤ f k*g (k+1)) : LR f g := by
  intro i j hij
  by_cases hj : 0 < f j
  · apply lr_adjacent_to_pair hij _ (fun k _ _ => h k)
    intro k hik hkj
    by_contra hn
    have hz : f k=0 := le_antisymm (le_of_not_gt hn) (hf.1 k)
    exact (ne_of_gt hj) (hf.2.2 k j hkj hz)
  · have hz : f j=0 := le_antisymm (le_of_not_gt hj) (hf.1 j)
    rw [hz,zero_mul]
    exact mul_nonneg (hf.1 i) (hg j)

theorem lc_hasMode_of_bounded {f : ℕ→ℤ} (hf : NoHoles f)
    (hLC : SeqLC f) (hz : ∃ n, f (n+1)=0) : ∃ p, HasMode f p := by
  classical
  obtain ⟨n,hn⟩ := hz
  let pred := fun i : ℕ => f (i+1) ≤ f i
  have hex : ∃ i, pred i := ⟨n,by unfold pred; rw [hn]; exact hf.1 n⟩
  let p := Nat.find hex
  have hp : pred p := Nat.find_spec hex
  refine ⟨p,?_,?_⟩
  · intro i hi
    exact le_of_lt (lt_of_not_ge (Nat.find_min hex hi))
  · intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hp
    | succ i hi ih =>
      by_cases hpos : 0 < f i
      · have hh := hLC i
        have hs := mul_le_mul_of_nonneg_right ih (hf.1 (i+1))
        have hs' : f i*f (i+2) ≤ f i*f (i+1) := by nlinarith only [hh,hs]
        exact le_of_mul_le_mul_left hs' hpos
      · have hzi : f i=0 := le_antisymm (le_of_not_gt hpos) (hf.1 i)
        rw [hf.2.2 i (i+2) (by omega) hzi,hf.2.2 i (i+1) (by omega) hzi]

theorem uncorrected_lc_hasMode (a b c : ℕ) (h : SeqLC (uncorrected a b c).coeff) :
    ∃ p, HasMode (uncorrected a b c).coeff p :=
  lc_hasMode_of_bounded (uncorrected_noHoles a b c) h
    ⟨a+b+2*c+1,uncorrected_zero_above a b c _ (by omega)⟩

theorem exact_uncorrected (a b c i : ℕ) :
    Exact.get (Exact.uncorrectedCoeffs a b c) i=(uncorrected a b c).coeff i := by
  simpa [uncorrected,reference,switched,low,high,paired] using Exact.represents_uncorrected a b c i

theorem baseFast_hasMode (a c : ℕ) (h : Exact.baseCaseFast a c=true) :
    ∃ p, HasMode (uncorrected a 0 c).coeff p := by
  unfold Exact.baseCaseFast at h
  simp only [Bool.and_eq_true_iff] at h
  have hlc := Exact.lcScan_sound _ h.1.1.1
  apply uncorrected_lc_hasMode a 0 c
  intro i
  simpa only [exact_uncorrected] using hlc i

theorem actual_small_hasMode (bound a b c : ℕ)
    (hbridge : Exact.bridgeFast bound=true) (hs : a+c < bound) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  have h := Exact.bridgeFast_sound hbridge
  have hbase := baseFast_hasMode a c (h.1 a c hs)
  have hu := uncorrected_unimodal_from_base a b c hbase
  by_cases ha : a=0
  · subst a
    by_cases hb : c+3 ≤ b
    · exact actual_unimodal_from_uncorrected b c hb hu
    · have hh := h.2 b c (by omega) (by omega)
      unfold Exact.correctionCaseFast at hh
      simp only [Bool.and_eq_true_iff] at hh
      obtain ⟨p,_,hp,_,_,_,_⟩ := Exact.correctedPairFast_sound hh.1.1
      refine ⟨p,?_⟩
      have he : Exact.get (Exact.spiderCoeffs 0 b c)=(omissionPoly 0 b c).coeff := funext (Exact.represents_spider 0 b c)
      rwa [← he]
  · rw [actual_eq_uncorrected a b c ha]
    exact hu

theorem actual_hasMode_of_bridge (hbridge : Exact.bridgeFast 540=true) (a b c : ℕ) :
    ∃ p, HasMode (omissionPoly a b c).coeff p := by
  by_cases hs : 539 ≤ a+c
  · exact actual_unimodal_large a b c hs
  · exact actual_small_hasMode 540 a b c hbridge (by omega)

/-- Conditional only on a kernel certificate for the stated finite bridge. -/
theorem unimodal_of_bridge (hbridge : Exact.bridgeFast 540=true) (a b c : ℕ) :
    ∃ p, ShortSpider_hasMode (ShortSpider_coeff a b c) p :=
  actual_mode_to_selected a b c (actual_hasMode_of_bridge hbridge a b c)

end ShortSpider
