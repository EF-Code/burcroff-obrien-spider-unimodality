import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! Exact graph encoding matching the compiled Prove2Me definitions.
All declarations in this module are definitions or proved lemmas. -/

def ShortSpider_arc (a b c u v : ℕ) : Prop :=
  u = 0 ∧
    ((∃ i : ℕ, i < a ∧ v = 1 + i) ∨
     (∃ i : ℕ, i < b ∧ v = 1 + a + 2 * i) ∨
     (∃ i : ℕ, i < c ∧ v = 1 + a + 2 * b + 3 * i)) ∨
  (∃ i : ℕ, i < b ∧ u = 1 + a + 2 * i ∧ v = u + 1) ∨
  (∃ i : ℕ, i < c ∧
    ((u = 1 + a + 2 * b + 3 * i ∧ v = u + 1) ∨
     (u = 2 + a + 2 * b + 3 * i ∧ v = u + 1)))

def ShortSpider_adj (a b c u v : ℕ) : Prop :=
  ShortSpider_arc a b c u v ∨ ShortSpider_arc a b c v u

noncomputable def ShortSpider_coeff (a b c k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (1 + a + 2 * b + 3 * c))).powerset.filter
    (fun S => S.card = k ∧
      ∀ v : Fin (1 + a + 2 * b + 3 * c),
        v ∈ S ∨ ∃ u ∈ S, ShortSpider_adj a b c u.val v.val)).card

def ShortSpider_hasMode (f : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ k : ℕ, k < m → f k ≤ f (k + 1)) ∧
  (∀ k : ℕ, m ≤ k → f (k + 1) ≤ f k)

def ShortSpider_modeStep (f g : ℕ → ℕ) : Prop :=
  ∃ m m' : ℕ, ShortSpider_hasMode f m ∧ ShortSpider_hasMode g m' ∧
    m ≤ m' ∧ m' ≤ m + 1

namespace ShortSpider

def order (a b c : ℕ) : ℕ := 1 + a + 2*b + 3*c

def oneRoot (i : ℕ) : ℕ := 1+i
def twoRoot (a i : ℕ) : ℕ := 1+a+2*i
def twoLeaf (a i : ℕ) : ℕ := 2+a+2*i
def threeRoot (a b i : ℕ) : ℕ := 1+a+2*b+3*i
def threeMid (a b i : ℕ) : ℕ := 2+a+2*b+3*i
def threeLeaf (a b i : ℕ) : ℕ := 3+a+2*b+3*i

theorem adj_symm {a b c u v : ℕ} :
    ShortSpider_adj a b c u v ↔ ShortSpider_adj a b c v u := by
  unfold ShortSpider_adj
  exact or_comm

theorem adj_irrefl (a b c u : ℕ) : ¬ ShortSpider_adj a b c u u := by
  unfold ShortSpider_adj ShortSpider_arc
  rintro (h | h) <;>
    rcases h with ⟨hu, ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩⟩ |
      ⟨i, hi, hu, hv⟩ | ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega

theorem adj_hub_iff (a b c u : ℕ) :
    ShortSpider_adj a b c 0 u ↔
      (∃ i < a, u = oneRoot i) ∨
      (∃ i < b, u = twoRoot a i) ∨
      (∃ i < c, u = threeRoot a b i) := by
  unfold ShortSpider_adj ShortSpider_arc oneRoot twoRoot threeRoot
  constructor
  · rintro (h | h)
    · rcases h with ⟨hu, hv⟩ | ⟨i, hi, hu, hv⟩ | ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact hv
      · omega
      · omega
      · omega
    · rcases h with ⟨hu, ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩⟩ |
        ⟨i, hi, hu, hv⟩ | ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · intro h
    exact Or.inl (Or.inl ⟨rfl, h⟩)

theorem adj_one_iff {a b c i u : ℕ} (hi : i < a) :
    ShortSpider_adj a b c (oneRoot i) u ↔ u = 0 := by
  unfold ShortSpider_adj ShortSpider_arc oneRoot
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · intro h
    exact Or.inr (Or.inl ⟨h, Or.inl ⟨i, hi, rfl⟩⟩)

theorem adj_twoRoot_iff {a b c i u : ℕ} (hi : i < b) :
    ShortSpider_adj a b c (twoRoot a i) u ↔ u = 0 ∨ u = twoLeaf a i := by
  unfold ShortSpider_adj ShortSpider_arc twoRoot twoLeaf
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, by omega⟩))

theorem adj_twoLeaf_iff {a b c i u : ℕ} (hi : i < b) :
    ShortSpider_adj a b c (twoLeaf a i) u ↔ u = twoRoot a i := by
  unfold ShortSpider_adj ShortSpider_arc twoRoot twoLeaf
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, h, by omega⟩))

theorem adj_threeRoot_iff {a b c i u : ℕ} (hi : i < c) :
    ShortSpider_adj a b c (threeRoot a b i) u ↔ u = 0 ∨ u = threeMid a b i := by
  unfold ShortSpider_adj ShortSpider_arc threeRoot threeMid
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inr ⟨i, hi, rfl⟩)⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, by omega⟩⟩))

theorem adj_threeMid_iff {a b c i u : ℕ} (hi : i < c) :
    ShortSpider_adj a b c (threeMid a b i) u ↔
      u = threeRoot a b i ∨ u = threeLeaf a b i := by
  unfold ShortSpider_adj ShortSpider_arc threeRoot threeMid threeLeaf
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨h, by omega⟩⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inr ⟨rfl, by omega⟩⟩))

theorem adj_threeLeaf_iff {a b c i u : ℕ} (hi : i < c) :
    ShortSpider_adj a b c (threeLeaf a b i) u ↔ u = threeMid a b i := by
  unfold ShortSpider_adj ShortSpider_arc threeMid threeLeaf
  constructor
  · rintro (h | h) <;>
      rcases h with ⟨hu, ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩⟩ |
        ⟨j, hj, hu, hv⟩ | ⟨j, hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  · intro h
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr ⟨h, by omega⟩⟩))

/-- Every vertex is the hub or occupies exactly one prescribed arm position;
this lemma asserts exhaustiveness. Disjointness is addressed separately. -/
theorem vertex_cases {a b c v : ℕ} (hv : v < order a b c) :
    v = 0 ∨ (∃ i < a, v = oneRoot i) ∨
      (∃ i < b, v = twoRoot a i) ∨ (∃ i < b, v = twoLeaf a i) ∨
      (∃ i < c, v = threeRoot a b i) ∨
      (∃ i < c, v = threeMid a b i) ∨
      (∃ i < c, v = threeLeaf a b i) := by
  unfold order at hv
  unfold oneRoot twoRoot twoLeaf threeRoot threeMid threeLeaf
  by_cases h0 : v = 0
  · exact Or.inl h0
  by_cases h1 : v ≤ a
  · exact Or.inr (Or.inl ⟨v-1, by omega, by omega⟩)
  by_cases h2 : v ≤ a+2*b
  · let i := (v-1-a)/2
    have hh : v = 1+a+2*i ∨ v = 2+a+2*i := by dsimp [i]; omega
    rcases hh with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, h⟩)))
  · let i := (v-1-a-2*b)/3
    have hh : v = 1+a+2*b+3*i ∨ v = 2+a+2*b+3*i ∨ v = 3+a+2*b+3*i := by
      dsimp [i]; omega
    rcases hh with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, h⟩)))))

end ShortSpider
