import ShortSpider.Config
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace ShortSpider

open Polynomial
open Classical
open scoped BigOperators

noncomputable section

/-- Weight of one vertex, with selected weight 1 and omitted weight z. -/
def bitWeight (z : Polynomial ℤ) (h : Bool) : Polynomial ℤ := if h then 1 else z

def pairWeight (z : Polynomial ℤ) (v : Bool × Bool) : Polynomial ℤ :=
  bitWeight z v.1 * bitWeight z v.2

def tripleWeight (z : Polynomial ℤ) (v : Bool × Bool × Bool) : Polynomial ℤ :=
  bitWeight z v.1 * bitWeight z v.2.1 * bitWeight z v.2.2

def armWeight {a b c : ℕ} (z : Polynomial ℤ)
    (u : Fin a → Bool) (v : Fin b → Bool × Bool) (w : Fin c → Bool × Bool × Bool) :
    Polynomial ℤ :=
  (∏ i, bitWeight z (u i)) * (∏ i, pairWeight z (v i)) *
    (∏ i, tripleWeight z (w i))

def configWeight {a b c : ℕ} (z : Polynomial ℤ) (C : Config a b c) : Polynomial ℤ :=
  bitWeight z C.1 * armWeight z C.2.1 C.2.2.1 C.2.2.2

theorem taggedProd_eq_weight {a b c : ℕ} (z : Polynomial ℤ) (C : Config a b c) :
    (∏ v : Vertex a b c, bitWeight z (fromConfig C v)) = configWeight z C := by
  have h2 (i : Fin b) :
      (∏ p : Fin 2, bitWeight z (fromConfig C (.inr (.inr (.inl (i,p)))))) =
        pairWeight z (C.2.2.1 i) := by
    rw [Fin.prod_univ_two]
    rfl
  have h3 (i : Fin c) :
      (∏ p : Fin 3, bitWeight z (fromConfig C (.inr (.inr (.inr (i,p)))))) =
        tripleWeight z (C.2.2.2 i) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_two]
    unfold tripleWeight
    rw [mul_assoc]
    rfl
  unfold configWeight armWeight
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_unique, h2, h3]
  simp only [fromConfig]
  ring

theorem configWeight_eq_pow {a b c : ℕ} (S : Finset (Fin (order a b c)))
    (z : Polynomial ℤ) :
    configWeight z (subsetConfigEquiv a b c S) = z ^ (order a b c - S.card) := by
  classical
  rw [← taggedProd_eq_weight]
  calc
    _ = ∏ v : Fin (order a b c), (if v ∈ S then 1 else z) := by
      apply Fintype.prod_equiv (vertexEquiv a b c)
      intro v
      unfold bitWeight
      simp only [config_bit_chosen, ← vertexEquiv_val, chosen_iff_mem]
    _ = _ := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
      have he : (Finset.univ.filter (fun x => x ∉ S)) = Sᶜ := by
        ext x
        simp
      rw [he, Finset.card_compl, Fintype.card_fin]

/-- Omission generating polynomial for the actual graph, expressed using
the proved equivalent local-validity predicate. -/
def omissionPoly (a b c : ℕ) : Polynomial ℤ :=
  ∑ S : Finset (Fin (order a b c)),
    if LocalValid a b c (chosen a b c S) then Polynomial.X ^ (order a b c - S.card) else 0

theorem omissionPoly_eq_configs (a b c : ℕ) :
    omissionPoly a b c =
      ∑ C : Config a b c, if ConfigValid C then configWeight Polynomial.X C else 0 := by
  classical
  unfold omissionPoly
  apply Fintype.sum_equiv (subsetConfigEquiv a b c)
  intro S
  simp only [config_valid_iff_local, configWeight_eq_pow]

theorem coeff_omissionPoly (a b c k : ℕ) (hk : k ≤ order a b c) :
    (omissionPoly a b c).coeff k = (ShortSpider_coeff a b c (order a b c-k) : ℤ) := by
  classical
  rw [coeff_eq_local]
  unfold omissionPoly
  rw [Polynomial.finset_sum_coeff, Finset.powerset_univ, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro S _
  have hs : S.card ≤ order a b c := by
    simpa only [Fintype.card_fin] using S.card_le_univ
  by_cases h : LocalValid a b c (chosen a b c S)
  · simp only [h, if_true, Polynomial.coeff_X_pow, and_true]
    simp only [show (k = order a b c-S.card) ↔ S.card = order a b c-k by omega]
  · simp [h]

end

end ShortSpider
