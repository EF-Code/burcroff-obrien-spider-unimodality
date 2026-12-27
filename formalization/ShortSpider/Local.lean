import ShortSpider.Graph

namespace ShortSpider

variable (a b c : ℕ)

/-- Domination using the actual finite range, with the selection represented
by a predicate on natural vertex labels. -/
def Dominates (a b c : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ v < order a b c, P v ∨ ∃ u < order a b c, P u ∧ ShortSpider_adj a b c v u

/-- Center condition and independent local arm conditions.
This explicitly reflects the claimed factorization. -/
def LocalValid (a b c : ℕ) (P : ℕ → Prop) : Prop :=
  (P 0 ∨ (∃ i < a, P (oneRoot i)) ∨
    (∃ i < b, P (twoRoot a i)) ∨ (∃ i < c, P (threeRoot a b i))) ∧
  (∀ i < a, P (oneRoot i) ∨ P 0) ∧
  (∀ i < b, P (twoRoot a i) ∨ P (twoLeaf a i)) ∧
  (∀ i < c, (P (threeMid a b i) ∨ P (threeLeaf a b i)) ∧
    (P 0 ∨ P (threeRoot a b i) ∨ P (threeMid a b i)))

theorem localValid_of_dominates {P : ℕ → Prop} (h : Dominates a b c P) :
    LocalValid a b c P := by
  unfold Dominates at h
  unfold LocalValid
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h 0 (by unfold order; omega) with h | ⟨u, hu, hp, ha⟩
    · exact Or.inl h
    · rcases (adj_hub_iff a b c u).mp ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, hp⟩))
  · intro i hi
    rcases h (oneRoot i) (by unfold order oneRoot; omega) with h | ⟨u, hu, hp, ha⟩
    · exact Or.inl h
    · rw [adj_one_iff hi] at ha
      exact Or.inr (ha ▸ hp)
  · intro i hi
    rcases h (twoLeaf a i) (by unfold order twoLeaf; omega) with h | ⟨u, hu, hp, ha⟩
    · exact Or.inr h
    · rw [adj_twoLeaf_iff hi] at ha
      exact Or.inl (ha ▸ hp)
  · intro i hi
    constructor
    · rcases h (threeLeaf a b i) (by unfold order threeLeaf; omega) with h | ⟨u, hu, hp, ha⟩
      · exact Or.inr h
      · rw [adj_threeLeaf_iff hi] at ha
        exact Or.inl (ha ▸ hp)
    · rcases h (threeRoot a b i) (by unfold order threeRoot; omega) with h | ⟨u, hu, hp, ha⟩
      · exact Or.inr (Or.inl h)
      · rcases (adj_threeRoot_iff hi).mp ha with h | h
        · exact Or.inl (h ▸ hp)
        · exact Or.inr (Or.inr (h ▸ hp))

theorem dominates_of_localValid {P : ℕ → Prop} (h : LocalValid a b c P) :
    Dominates a b c P := by
  rcases h with ⟨hh, h1, h2, h3⟩
  intro v hv
  rcases vertex_cases hv with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ |
      ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rcases hh with hh | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact Or.inl hh
    · exact Or.inr ⟨oneRoot i, by unfold order oneRoot; omega, h,
        (adj_hub_iff a b c _).mpr (Or.inl ⟨i, hi, rfl⟩)⟩
    · exact Or.inr ⟨twoRoot a i, by unfold order twoRoot; omega, h,
        (adj_hub_iff a b c _).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩))⟩
    · exact Or.inr ⟨threeRoot a b i, by unfold order threeRoot; omega, h,
        (adj_hub_iff a b c _).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩
  · rcases h1 i hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, by unfold order; omega, h, (adj_one_iff hi).mpr rfl⟩
  · rcases h2 i hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨twoLeaf a i, by unfold order twoLeaf; omega, h,
        (adj_twoRoot_iff hi).mpr (Or.inr rfl)⟩
  · rcases h2 i hi with h | h
    · exact Or.inr ⟨twoRoot a i, by unfold order twoRoot; omega, h,
        (adj_twoLeaf_iff hi).mpr rfl⟩
    · exact Or.inl h
  · rcases (h3 i hi).2 with h | h | h
    · exact Or.inr ⟨0, by unfold order; omega, h,
        (adj_threeRoot_iff hi).mpr (Or.inl rfl)⟩
    · exact Or.inl h
    · exact Or.inr ⟨threeMid a b i, by unfold order threeMid; omega, h,
        (adj_threeRoot_iff hi).mpr (Or.inr rfl)⟩
  · rcases (h3 i hi).1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨threeLeaf a b i, by unfold order threeLeaf; omega, h,
        (adj_threeMid_iff hi).mpr (Or.inr rfl)⟩
  · rcases (h3 i hi).1 with h | h
    · exact Or.inr ⟨threeMid a b i, by unfold order threeMid; omega, h,
        (adj_threeLeaf_iff hi).mpr rfl⟩
    · exact Or.inl h

theorem dominates_iff_localValid (P : ℕ → Prop) :
    Dominates a b c P ↔ LocalValid a b c P :=
  ⟨localValid_of_dominates a b c, dominates_of_localValid a b c⟩

/-- The predicate returned by a concrete vertex subset. -/
def chosen (a b c : ℕ) (S : Finset (Fin (order a b c))) (v : ℕ) : Prop :=
  ∃ u ∈ S, u.val = v

theorem chosen_iff_mem (S : Finset (Fin (order a b c))) (v : Fin (order a b c)) :
    chosen a b c S v.val ↔ v ∈ S := by
  unfold chosen
  constructor
  · rintro ⟨u, hu, he⟩
    have : u = v := Fin.ext he
    exact this ▸ hu
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem dominates_chosen_iff (S : Finset (Fin (order a b c))) :
    Dominates a b c (chosen a b c S) ↔
      ∀ v : Fin (order a b c), v ∈ S ∨ ∃ u ∈ S, ShortSpider_adj a b c u.val v.val := by
  constructor
  · intro h v
    rcases h v.val v.isLt with hp | ⟨u, hu, hpu, ha⟩
    · exact Or.inl ((chosen_iff_mem a b c S v).mp hp)
    · rcases hpu with ⟨w, hw, hwu⟩
      exact Or.inr ⟨w, hw, (adj_symm).mp (hwu ▸ ha)⟩
  · intro h v hv
    let w : Fin (order a b c) := ⟨v,hv⟩
    rcases h w with hw | ⟨u, hu, ha⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨u.val, u.isLt, ⟨u, hu, rfl⟩, adj_symm.mp ha⟩

open Classical in
theorem coeff_eq_local (k : ℕ) :
    ShortSpider_coeff a b c k =
      ((Finset.univ : Finset (Fin (order a b c))).powerset.filter
        (fun S : Finset (Fin (order a b c)) => S.card = k ∧ LocalValid a b c (chosen a b c S))).card := by
  classical
  unfold ShortSpider_coeff
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (dominates_iff_localValid a b c _).mp
      ((dominates_chosen_iff a b c S).mpr h.2.2)⟩
  · intro h
    exact ⟨h.1, h.2.1, (dominates_chosen_iff a b c S).mp
      ((dominates_iff_localValid a b c _).mpr h.2.2)⟩

end ShortSpider
