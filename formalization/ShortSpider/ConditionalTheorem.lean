import ShortSpider.ExceptionAssembly

namespace ShortSpider
open Polynomial

/-- The only remaining premise is the specific, executable finite
bridge certificate. All small/large and exceptional branches are
assembled against actual graph coefficients. -/
theorem actual_step_add1_of_bridge (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a+1) b c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hs : 540 ≤ a+c
  · exact large_step_add1 a b c p q hs hp hq
  · exact small_step_add1 hbridge a b c p q (by omega) hp hq

theorem actual_step_extend1_of_bridge (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ) (ha : 0 < a)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly (a-1) (b+1) c).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hs : 540 ≤ a+c
  · exact large_step_extend1 a b c p q hs ha hp hq
  · by_cases he : c=0 ∧ (a=3 ∨ a=4)
    · obtain ⟨rfl,ha'⟩ := he
      exact exception_step hbridge a b p q ha' hp hq
    · exact small_step_extend1_nonexception hbridge a b c p q (by omega) ha he hp hq

theorem actual_step_extend2_of_bridge (hbridge : Exact.bridgeFast 540=true)
    (a b c p q : ℕ) (hb : 0 < b)
    (hp : FirstMode (omissionPoly a b c).coeff p)
    (hq : FirstMode (omissionPoly a (b-1) (c+1)).coeff q) : p ≤ q ∧ q ≤ p+1 := by
  by_cases hs : 540 ≤ a+c
  · exact large_step_extend2 a b c p q hs hb hp hq
  · exact small_step_extend2 hbridge a b c p q (by omega) hb hp hq

theorem selectedStep_of_actual_bridge (hbridge : Exact.bridgeFast 540=true)
    (a b c A B C : ℕ) (ho : order A B C=order a b c+1)
    (hstep : ∀ p q,
      FirstMode (omissionPoly a b c).coeff p →
      FirstMode (omissionPoly A B C).coeff q → p ≤ q ∧ q ≤ p+1) :
    ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff A B C) := by
  obtain ⟨p,hp⟩ := actual_hasMode_of_bridge hbridge a b c
  obtain ⟨q,hq⟩ := actual_hasMode_of_bridge hbridge A B C
  obtain ⟨i,hi⟩ := firstMode_exists hp
  obtain ⟨j,hj⟩ := firstMode_exists hq
  exact actual_step_to_selected a b c A B C i j ho (firstMode_hasMode hp hi)
    (firstMode_hasMode hq hj) hi hj (hstep i j hi hj)

/-- This is precisely the Prove2Me adjacent-mode milestone, with an
explicit, not assumed, finite bridge premise. -/
theorem adjacentModes_of_bridge (hbridge : Exact.bridgeFast 540=true) :
    ∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1)) := by
  intro a b c
  constructor
  · exact selectedStep_of_actual_bridge hbridge a b c (a+1) b c
      (by unfold order; omega) (actual_step_add1_of_bridge hbridge a b c)
  · constructor
    · apply selectedStep_of_actual_bridge hbridge (a+1) b c a (b+1) c
        (by unfold order; omega)
      intro p q hp hq
      exact actual_step_extend1_of_bridge hbridge (a+1) b c p q (by omega) hp
        (by simpa using hq)
    · apply selectedStep_of_actual_bridge hbridge a (b+1) c a b (c+1)
        (by unfold order; omega)
      intro p q hp hq
      exact actual_step_extend2_of_bridge hbridge a (b+1) c p q (by omega) hp
        (by simpa using hq)

/-- Complete combined goal modulo a single concrete kernel-computable
boolean equality. No mathematical lemma is left as an axiom. -/
theorem conjecture37_of_bridge (hbridge : Exact.bridgeFast 540=true) :
    (∀ a b c : ℕ, ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m) ∧
    (∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1))) :=
  ⟨unimodal_of_bridge hbridge,adjacentModes_of_bridge hbridge⟩

end ShortSpider
