import ShortSpider.Vertices
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod

namespace ShortSpider

abbrev Config (a b c : ℕ) :=
  Bool × ((Fin a → Bool) × ((Fin b → Bool × Bool) × (Fin c → Bool × Bool × Bool)))

def toConfig {a b c : ℕ} (f : Vertex a b c → Bool) : Config a b c :=
  ⟨f (.inl ()),
    fun i => f (.inr (.inl i)),
    fun i => ⟨f (.inr (.inr (.inl (i,0)))), f (.inr (.inr (.inl (i,1))))⟩,
    fun i => ⟨f (.inr (.inr (.inr (i,0)))),
              f (.inr (.inr (.inr (i,1)))),
              f (.inr (.inr (.inr (i,2))))⟩⟩

def fromConfig {a b c : ℕ} (C : Config a b c) : Vertex a b c → Bool
  | .inl _ => C.1
  | .inr (.inl i) => C.2.1 i
  | .inr (.inr (.inl (i,p))) => if p = 0 then (C.2.2.1 i).1 else (C.2.2.1 i).2
  | .inr (.inr (.inr (i,p))) => if p = 0 then (C.2.2.2 i).1 else
      if p = 1 then (C.2.2.2 i).2.1 else (C.2.2.2 i).2.2

def configEquiv (a b c : ℕ) : (Vertex a b c → Bool) ≃ Config a b c where
  toFun := toConfig
  invFun := fromConfig
  left_inv f := by
    funext v
    rcases v with ⟨⟩ | (i | (⟨i,p⟩ | ⟨i,p⟩))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · fin_cases p <;> rfl
  right_inv C := by
    rcases C with ⟨h,u,v,w⟩
    rfl

noncomputable def subsetBoolEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → Bool) where
  toFun S := fun v => decide (v ∈ S)
  invFun f := Finset.univ.filter (fun v => f v = true)
  left_inv S := by
    ext v
    simp
  right_inv f := by
    funext v
    cases h : f v <;> simp [h]

noncomputable def subsetConfigEquiv (a b c : ℕ) :
    Finset (Fin (order a b c)) ≃ Config a b c :=
  (subsetBoolEquiv (Fin (order a b c))).trans
    ((Equiv.arrowCongr (vertexEquiv a b c).symm (Equiv.refl Bool)).trans
      (configEquiv a b c))

theorem config_bit_chosen {a b c : ℕ} (S : Finset (Fin (order a b c))) (v : Vertex a b c) :
    fromConfig (subsetConfigEquiv a b c S) v = true ↔ chosen a b c S (label v) := by
  have h : fromConfig (subsetConfigEquiv a b c S) v = decide (vertexEquiv a b c v ∈ S) := by
    change fromConfig (toConfig (fun w => decide (vertexEquiv a b c w ∈ S))) v = _
    exact congrFun ((configEquiv a b c).left_inv _) _
  rw [h, decide_eq_true_eq]
  exact (chosen_iff_mem a b c S (vertexEquiv a b c v)).symm

/-- Exact local conditions on tagged assignments. -/
def ConfigValid {a b c : ℕ} (C : Config a b c) : Prop :=
  (C.1 = true ∨ (∃ i, C.2.1 i = true) ∨
    (∃ i, (C.2.2.1 i).1 = true) ∨ (∃ i, (C.2.2.2 i).1 = true)) ∧
  (∀ i, C.2.1 i = true ∨ C.1 = true) ∧
  (∀ i, (C.2.2.1 i).1 = true ∨ (C.2.2.1 i).2 = true) ∧
  (∀ i, ((C.2.2.2 i).2.1 = true ∨ (C.2.2.2 i).2.2 = true) ∧
    (C.1 = true ∨ (C.2.2.2 i).1 = true ∨ (C.2.2.2 i).2.1 = true))

theorem config_valid_iff_local {a b c : ℕ} (S : Finset (Fin (order a b c))) :
    ConfigValid (subsetConfigEquiv a b c S) ↔ LocalValid a b c (chosen a b c S) := by
  have hh : (subsetConfigEquiv a b c S).1 = true ↔ chosen a b c S 0 :=
    config_bit_chosen S (.inl ())
  have h1 (i : Fin a) : (subsetConfigEquiv a b c S).2.1 i = true ↔
      chosen a b c S (oneRoot i.val) := config_bit_chosen S (.inr (.inl i))
  have h2r (i : Fin b) : ((subsetConfigEquiv a b c S).2.2.1 i).1 = true ↔
      chosen a b c S (twoRoot a i.val) := by
    simpa only [fromConfig, if_pos rfl, label, twoRoot, Fin.val_zero, Nat.add_zero] using
      config_bit_chosen S (.inr (.inr (.inl (i,0))))
  have h2l (i : Fin b) : ((subsetConfigEquiv a b c S).2.2.1 i).2 = true ↔
      chosen a b c S (twoLeaf a i.val) := by
    have e : @label a b c (.inr (.inr (.inl (i,1)))) = twoLeaf a i.val := by
      simp [label, twoLeaf]; omega
    rw [← e]
    exact config_bit_chosen S (.inr (.inr (.inl (i,1))))
  have h3r (i : Fin c) : ((subsetConfigEquiv a b c S).2.2.2 i).1 = true ↔
      chosen a b c S (threeRoot a b i.val) := by
    simpa only [fromConfig, if_pos rfl, label, threeRoot, Fin.val_zero, Nat.add_zero] using
      config_bit_chosen S (.inr (.inr (.inr (i,0))))
  have h3m (i : Fin c) : ((subsetConfigEquiv a b c S).2.2.2 i).2.1 = true ↔
      chosen a b c S (threeMid a b i.val) := by
    have e : @label a b c (.inr (.inr (.inr (i,1)))) = threeMid a b i.val := by
      simp [label, threeMid]; omega
    rw [← e]
    exact config_bit_chosen S (.inr (.inr (.inr (i,1))))
  have h3l (i : Fin c) : ((subsetConfigEquiv a b c S).2.2.2 i).2.2 = true ↔
      chosen a b c S (threeLeaf a b i.val) := by
    have e : @label a b c (.inr (.inr (.inr (i,2)))) = threeLeaf a b i.val := by
      simp [label, threeLeaf]; omega
    rw [← e]
    exact config_bit_chosen S (.inr (.inr (.inr (i,2))))
  unfold ConfigValid LocalValid
  simp only [hh, h1, h2r, h2l, h3r, h3m, h3l, Fin.exists_iff, Fin.forall_iff, exists_prop]

end ShortSpider
