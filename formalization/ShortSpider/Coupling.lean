import ShortSpider.AnalyticScalars
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ShortSpider.Coupling

open scoped BigOperators

/-- Cumulative mass below k. Using natural-number labels avoids any edge
case at support endpoints. -/
def cdf (u : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, u j

@[simp] theorem cdf_zero (u : ℕ → ℝ) : cdf u 0=0 := by simp [cdf]
@[simp] theorem cdf_succ (u : ℕ → ℝ) (k : ℕ) : cdf u (k+1)=cdf u k+u k := by
  simp [cdf,Finset.sum_range_succ]

/-- Stochastic comparison from global likelihood-ratio order.
The proof is a prefix-tail double sum, not an unverified probabilistic
coupling assertion. Both probability masses have normalized total 1. -/
theorem cdf_le_of_lr (u v : ℕ → ℝ) (N k : ℕ) (hk : k≤N)
    (hu : cdf u N=1) (hv : cdf v N=1)
    (hlr : ∀ i j, i<j → j<N → u i*v j≤v i*u j) :
    cdf u k≤cdf v k := by
  classical
  let A := Finset.range k
  let B := (Finset.range N).filter (fun j => k≤j)
  have hpart_u : cdf u k + ∑ j ∈ B, u j = 1 := by
    rw [← hu]
    unfold cdf
    have hA : (Finset.range N).filter (fun j => j<k)=Finset.range k := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← hA]
    unfold B
    have hB : (Finset.range N).filter (fun j => k≤j) =
        (Finset.range N).filter (fun j => ¬ j<k) := by
      ext x
      simp [not_lt]
    rw [hB,Finset.sum_filter_add_sum_filter_not]
  have hpart_v : cdf v k + ∑ j ∈ B, v j = 1 := by
    rw [← hv]
    unfold cdf
    have hA : (Finset.range N).filter (fun j => j<k)=Finset.range k := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← hA]
    unfold B
    have hB : (Finset.range N).filter (fun j => k≤j) =
        (Finset.range N).filter (fun j => ¬ j<k) := by
      ext x
      simp [not_lt]
    rw [hB,Finset.sum_filter_add_sum_filter_not]
  have hc : (cdf u k)*(∑ j ∈ B,v j)≤(cdf v k)*(∑ j ∈ B,u j) := by
    unfold cdf
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j<N ∧ k≤j := by simpa [B] using hj
    have hi' : i<k := Finset.mem_range.mp hi
    exact hlr i j (by omega) hj'.1
  have hu' : (∑ j ∈ B, u j)=1-cdf u k := by linarith
  have hv' : (∑ j ∈ B, v j)=1-cdf v k := by linarith
  rw [hu',hv'] at hc
  nlinarith

/-- The mass that must delete a high bit at upper high count j.
No division is needed, including zero-mass support endpoints. -/
def highMass (u v : ℕ → ℝ) (j : ℕ) : ℝ := cdf v j-cdf u j

theorem highMass_reconstruct (u v : ℕ → ℝ) (j : ℕ) :
    v j=u j-highMass u v j+highMass u v (j+1) := by
  simp only [highMass,cdf_succ]
  ring

/-- The two stochastic comparisons (unshifted and shifted) make the mass
transport feasible at every individual upper rank. -/
theorem highMass_feasible (u v : ℕ → ℝ) (j : ℕ)
    (hlo : cdf u j≤cdf v j) (hhi : cdf v j≤cdf u (j+1)) :
    0≤highMass u v j ∧ highMass u v j≤u j := by
  rw [cdf_succ] at hhi
  unfold highMass
  constructor <;> linarith

/-- If two candidate lower distributions have ordered cumulative masses,
their inferred high-deletion masses have the same ordering. -/
theorem highMass_order (u v w : ℕ → ℝ) (j : ℕ)
    (h : cdf v j≤cdf w j) : highMass u v j≤highMass u w j := by
  unfold highMass
  linarith

theorem highMass_probability (u v : ℕ → ℝ) (j : ℕ)
    (hu : 0<u j) (hlo : cdf u j≤cdf v j) (hhi : cdf v j≤cdf u (j+1)) :
    0≤highMass u v j/u j ∧ highMass u v j/u j≤1 := by
  obtain ⟨ha,hb⟩ := highMass_feasible u v j hlo hhi
  exact ⟨div_nonneg ha hu.le,(div_le_one hu).2 hb⟩

/-- Converting the high-deletion bounds into per-bit upper bounds. -/
theorem per_bit_bounds {j k α : ℝ} (hj : 0<j) (hj' : j<k)
    (hlo : j/(j+2*(k-j))≤α) (hhi : α≤j/k) :
    α/j≤1/k ∧ (1-α)/(k-j)≤2/k := by
  have hk : 0<k := by linarith
  have hr : 0<k-j := by linarith
  have hden : 0<j+2*(k-j) := by positivity
  constructor
  · apply (div_le_div_iff₀ hj hk).2
    have h := (le_div_iff₀ hk).mp hhi
    linarith
  · apply (div_le_div_iff₀ hr hk).2
    have h := (div_le_iff₀ hden).mp hlo
    have h₁ : 1-α≤2*(k-j)/(j+2*(k-j)) := by
      rw [show 2*(k-j)/(j+2*(k-j)) = 1-j/(j+2*(k-j)) by field_simp <;> ring]
      linarith
    have h₂ : 2*(k-j)/(j+2*(k-j)) ≤ 2*(k-j)/k := by
      apply div_le_div_of_nonneg_left (by positivity) hk
      linarith
    exact (le_div_iff₀ hk).mp (h₁.trans h₂)

end ShortSpider.Coupling
