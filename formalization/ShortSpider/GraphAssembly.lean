import ShortSpider.LargeModeStep

namespace ShortSpider
open Polynomial

theorem actual_coeff_nonneg (a b c i : ℕ) : 0 ≤ (omissionPoly a b c).coeff i := by
  cases i with
  | zero => rw [omission_coeff_zero]; exact (reference_rankBounds a b c).1 0
  | succ i => rw [omission_coeff_succ]; exact add_nonneg ((reference_rankBounds a b c).1 _) (successful_bounded a b c i).1

theorem selected_coeff_above_order (a b c k : ℕ) (hk : order a b c < k) :
    ShortSpider_coeff a b c k=0 := by
  classical
  unfold ShortSpider_coeff
  have he : ((Finset.univ : Finset (Fin (order a b c))).powerset.filter
      (fun S => S.card = k ∧
        ∀ v : Fin (order a b c), v ∈ S ∨ ∃ u ∈ S, ShortSpider_adj a b c u.val v.val))=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro S hS
    have hScard := (Finset.mem_filter.mp hS).2.1
    have hcard : S.card ≤ order a b c := by
      simpa only [Fintype.card_fin] using S.card_le_univ
    omega
  change (((Finset.univ : Finset (Fin (order a b c))).powerset.filter
      (fun S => S.card = k ∧
        ∀ v : Fin (order a b c), v ∈ S ∨ ∃ u ∈ S, ShortSpider_adj a b c u.val v.val)).card)=0
  rw [he,Finset.card_empty]

theorem selected_reverse (a b c : ℕ) :
    (fun k => (ShortSpider_coeff a b c k:ℤ)) = reverseSeq (order a b c) (omissionPoly a b c).coeff := by
  funext k
  by_cases hk : k ≤ order a b c
  · rw [reverseSeq,if_pos hk,coeff_omissionPoly a b c (order a b c-k) (by omega),
      show order a b c-(order a b c-k)=k by omega]
  · rw [reverseSeq,if_neg hk,selected_coeff_above_order a b c k (by omega)]
    rfl

theorem firstMode_le_order (a b c p : ℕ) (h : FirstMode (omissionPoly a b c).coeff p) :
    p ≤ order a b c := by
  have hh := (actual_firstMode_band a b c p h).2
  unfold order
  omega

theorem omission_to_selected_mode (a b c p : ℕ)
    (hp : HasMode (omissionPoly a b c).coeff p) (hle : p ≤ order a b c) :
    ShortSpider_hasMode (ShortSpider_coeff a b c) (order a b c-p) := by
  have h := mode_reverse (actual_coeff_nonneg a b c) hle hp
  rw [← selected_reverse] at h
  constructor
  · intro i hi
    have hh := h.1 i hi
    dsimp only at hh
    exact_mod_cast hh
  · intro i hi
    have hh := h.2 i hi
    dsimp only at hh
    exact_mod_cast hh

theorem actual_mode_to_selected (a b c : ℕ)
    (h : ∃ p, HasMode (omissionPoly a b c).coeff p) :
    ∃ p, ShortSpider_hasMode (ShortSpider_coeff a b c) p := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := firstMode_exists hp
  exact ⟨order a b c-q,omission_to_selected_mode a b c q
    (firstMode_hasMode hp hq) (firstMode_le_order a b c q hq)⟩

theorem actual_step_to_selected (a b c A B C p q : ℕ)
    (ho : order A B C=order a b c+1)
    (hp : HasMode (omissionPoly a b c).coeff p)
    (hq : HasMode (omissionPoly A B C).coeff q)
    (hp' : FirstMode (omissionPoly a b c).coeff p)
    (hq' : FirstMode (omissionPoly A B C).coeff q)
    (hstep : p ≤ q ∧ q ≤ p+1) :
    ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff A B C) := by
  have hpo := firstMode_le_order a b c p hp'
  have hqo := firstMode_le_order A B C q hq'
  exact ⟨order a b c-p,order A B C-q,
    omission_to_selected_mode a b c p hp hpo,omission_to_selected_mode A B C q hq hqo,
    by omega,by omega⟩

/-- Public graph coefficient unimodality, restricted only by the
analytic threshold. Exact same coefficient definition as Prove2Me. -/
theorem unimodal_large (a b c : ℕ) (hs : 539 ≤ a+c) :
    ∃ p, ShortSpider_hasMode (ShortSpider_coeff a b c) p :=
  actual_mode_to_selected a b c (actual_unimodal_large a b c hs)

theorem adjacentModes_large (a b c : ℕ) (hs : 540 ≤ a+c) :
    ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
    (0 < a → ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a-1) (b+1) c)) ∧
    (0 < b → ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff a (b-1) (c+1))) := by
  obtain ⟨p,hp⟩ := actual_unimodal_large a b c (by omega)
  obtain ⟨m,hm⟩ := firstMode_exists hp
  have hmm := firstMode_hasMode hp hm
  constructor
  · obtain ⟨q,hq⟩ := actual_unimodal_large (a+1) b c (by omega)
    obtain ⟨n,hn⟩ := firstMode_exists hq
    exact actual_step_to_selected a b c (a+1) b c m n
      (by unfold order; omega) hmm (firstMode_hasMode hq hn) hm hn
      (large_step_add1 a b c m n hs hm hn)
  · constructor
    · intro ha
      obtain ⟨q,hq⟩ := actual_unimodal_large (a-1) (b+1) c (by omega)
      obtain ⟨n,hn⟩ := firstMode_exists hq
      exact actual_step_to_selected a b c (a-1) (b+1) c m n
        (by unfold order; omega) hmm (firstMode_hasMode hq hn) hm hn
        (large_step_extend1 a b c m n hs ha hm hn)
    · intro hb
      obtain ⟨q,hq⟩ := actual_unimodal_large a (b-1) (c+1) (by omega)
      obtain ⟨n,hn⟩ := firstMode_exists hq
      exact actual_step_to_selected a b c a (b-1) (c+1) m n
        (by unfold order; omega) hmm (firstMode_hasMode hq hn) hm hn
        (large_step_extend2 a b c m n hs hb hm hn)

end ShortSpider
