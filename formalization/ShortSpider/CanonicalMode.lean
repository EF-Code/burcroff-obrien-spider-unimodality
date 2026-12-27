import ShortSpider.Certificate.CombinedAll

namespace ShortSpider

theorem actual_firstMode_exists_complete (a b c : ℕ) :
    ∃ p, FirstMode (omissionPoly a b c).coeff p := by
  obtain ⟨q,hq⟩ := actual_hasMode_of_masked_combined Exact.combinedBridge540 a b c
  exact firstMode_exists hq

noncomputable def canonicalOmissionMode (a b c : ℕ) : ℕ :=
  Classical.choose (actual_firstMode_exists_complete a b c)

theorem canonicalOmissionMode_first (a b c : ℕ) :
    FirstMode (omissionPoly a b c).coeff (canonicalOmissionMode a b c) :=
  Classical.choose_spec (actual_firstMode_exists_complete a b c)

noncomputable def canonicalSelectedMode (a b c : ℕ) : ℕ :=
  order a b c-canonicalOmissionMode a b c

theorem canonicalSelectedMode_hasMode (a b c : ℕ) :
    ShortSpider_hasMode (ShortSpider_coeff a b c) (canonicalSelectedMode a b c) := by
  obtain ⟨p,hp⟩ := actual_hasMode_of_masked_combined Exact.combinedBridge540 a b c
  have hfirst := canonicalOmissionMode_first a b c
  exact omission_to_selected_mode a b c _ (firstMode_hasMode hp hfirst) (firstMode_le_order a b c _ hfirst)

theorem canonicalSelectedMode_step (a b c A B C : ℕ)
    (horder : order A B C=order a b c+1)
    (hstep : canonicalOmissionMode a b c≤canonicalOmissionMode A B C ∧
      canonicalOmissionMode A B C≤canonicalOmissionMode a b c+1) :
    canonicalSelectedMode a b c≤canonicalSelectedMode A B C ∧
      canonicalSelectedMode A B C≤canonicalSelectedMode a b c+1 := by
  have hp := firstMode_le_order a b c _ (canonicalOmissionMode_first a b c)
  have hq := firstMode_le_order A B C _ (canonicalOmissionMode_first A B C)
  unfold canonicalSelectedMode
  omega

theorem canonicalSelectedMode_add1 (a b c : ℕ) :
    canonicalSelectedMode a b c≤canonicalSelectedMode (a+1) b c ∧
      canonicalSelectedMode (a+1) b c≤canonicalSelectedMode a b c+1 := by
  apply canonicalSelectedMode_step _ _ _ _ _ _ (by unfold order; omega)
  exact actual_step_add1_of_masked_combined Exact.combinedBridge540 a b c _ _
    (canonicalOmissionMode_first a b c) (canonicalOmissionMode_first (a+1) b c)

theorem canonicalSelectedMode_extend1 (a b c : ℕ) :
    canonicalSelectedMode (a+1) b c≤canonicalSelectedMode a (b+1) c ∧
      canonicalSelectedMode a (b+1) c≤canonicalSelectedMode (a+1) b c+1 := by
  apply canonicalSelectedMode_step _ _ _ _ _ _ (by unfold order; omega)
  apply actual_step_extend1_of_masked_combined Exact.combinedBridge540 (a+1) b c _ _ (by omega)
    (canonicalOmissionMode_first (a+1) b c)
  simpa using canonicalOmissionMode_first a (b+1) c

theorem canonicalSelectedMode_extend2 (a b c : ℕ) :
    canonicalSelectedMode a (b+1) c≤canonicalSelectedMode a b (c+1) ∧
      canonicalSelectedMode a b (c+1)≤canonicalSelectedMode a (b+1) c+1 := by
  apply canonicalSelectedMode_step _ _ _ _ _ _ (by unfold order; omega)
  apply actual_step_extend2_of_masked_combined Exact.combinedBridge540 a (b+1) c _ _ (by omega)
    (canonicalOmissionMode_first a (b+1) c)
  simpa using canonicalOmissionMode_first a b (c+1)

/-- A single consistent mode selection works simultaneously on every edge
of the short-arm spider parameter lattice. -/
theorem coherentModeSelection :
    ∃ μ : ℕ→ℕ→ℕ→ℕ,
      (∀ a b c, ShortSpider_hasMode (ShortSpider_coeff a b c) (μ a b c)) ∧
      (∀ a b c, (μ a b c≤μ (a+1) b c ∧ μ (a+1) b c≤μ a b c+1) ∧
        (μ (a+1) b c≤μ a (b+1) c ∧ μ a (b+1) c≤μ (a+1) b c+1) ∧
        (μ a (b+1) c≤μ a b (c+1) ∧ μ a b (c+1)≤μ a (b+1) c+1)) :=
  ⟨canonicalSelectedMode,canonicalSelectedMode_hasMode,
    fun a b c=>⟨canonicalSelectedMode_add1 a b c,canonicalSelectedMode_extend1 a b c,canonicalSelectedMode_extend2 a b c⟩⟩

#print axioms coherentModeSelection

end ShortSpider
