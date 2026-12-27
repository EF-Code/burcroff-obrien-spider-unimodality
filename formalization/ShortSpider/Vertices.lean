import ShortSpider.Local
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace ShortSpider

/-- Tagged arm type: one hub, and independently indexed arms with each
position in a length-two or length-three arm explicitly represented. -/
abbrev Vertex (a b c : ℕ) := Unit ⊕ (Fin a ⊕ ((Fin b × Fin 2) ⊕ (Fin c × Fin 3)))

def label {a b c : ℕ} : Vertex a b c → ℕ
  | .inl _ => 0
  | .inr (.inl i) => 1 + i.val
  | .inr (.inr (.inl (i,r))) => 1 + a + 2*i.val + r.val
  | .inr (.inr (.inr (i,r))) => 1 + a + 2*b + 3*i.val + r.val

theorem label_lt {a b c : ℕ} (v : Vertex a b c) : label v < order a b c := by
  rcases v with u | (i | (⟨i,r⟩ | ⟨i,r⟩)) <;> simp only [label, order] <;> omega

theorem label_injective {a b c : ℕ} : Function.Injective (@label a b c) := by
  intro x y h
  rcases x with u | (i | (⟨i,r⟩ | ⟨i,r⟩)) <;>
    rcases y with v | (j | (⟨j,s⟩ | ⟨j,s⟩)) <;>
    simp only [label] at h <;>
    (try simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl]) <;>
    first | exact Subsingleton.elim _ _ |
      apply Fin.ext; omega |
      constructor <;> apply Fin.ext <;> omega |
      omega

theorem vertexMap_surjective (a b c : ℕ) :
    Function.Surjective (fun v : Vertex a b c => (⟨label v, label_lt v⟩ : Fin (order a b c))) := by
  intro v
  rcases vertex_cases v.isLt with hh | ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩ |
      ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩ | ⟨i,hi,hh⟩
  · exact ⟨.inl (), Fin.ext hh.symm⟩
  · exact ⟨.inr (.inl ⟨i,hi⟩), Fin.ext hh.symm⟩
  · refine ⟨.inr (.inr (.inl (⟨i,hi⟩,0))), Fin.ext ?_⟩
    simp only [label, Fin.val_zero, Nat.add_zero]
    exact hh.symm
  · refine ⟨.inr (.inr (.inl (⟨i,hi⟩,1))), Fin.ext ?_⟩
    simp only [label, twoLeaf] at *
    omega
  · refine ⟨.inr (.inr (.inr (⟨i,hi⟩,0))), Fin.ext ?_⟩
    simp only [label, Fin.val_zero, Nat.add_zero]
    exact hh.symm
  · refine ⟨.inr (.inr (.inr (⟨i,hi⟩,1))), Fin.ext ?_⟩
    simp only [label, threeMid] at *
    omega
  · refine ⟨.inr (.inr (.inr (⟨i,hi⟩,2))), Fin.ext ?_⟩
    simp only [label, threeLeaf] at *
    omega

noncomputable def vertexEquiv (a b c : ℕ) : Vertex a b c ≃ Fin (order a b c) :=
  Equiv.ofBijective (fun v => ⟨label v, label_lt v⟩)
    ⟨fun _ _ h => label_injective (congrArg Fin.val h), vertexMap_surjective a b c⟩

@[simp] theorem vertexEquiv_val {a b c : ℕ} (v : Vertex a b c) :
    (vertexEquiv a b c v).val = label v := rfl

end ShortSpider
