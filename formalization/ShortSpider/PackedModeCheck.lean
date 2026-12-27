import ShortSpider.PackedDigits
import ShortSpider.FastChecks

namespace ShortSpider.Packed

def checkMode (w n P k : ℕ) : Bool :=
  let B := 2^w
  let G := 2^(w-1)
  let T := P/B
  let mask := guardMask B G n
  let pos := mask+T-P
  let neg := mask+P-T
  let pre := guardMask B G k
  let post := B^k * guardMask B G (n-k)
  decide (k<n) && (pos &&& pre == pre) && (neg &&& post == post) &&
    decide (0 < P/B^k % B ∧ (k=0 ∨ P/B^(k-1)%B < P/B^k%B))

theorem checkMode_sound (w n P k : ℕ) (f : ℕ→ℕ) (hw : 0<w)
    (hf : ∀ i, f i<2^(w-1)) (hz : ∀ i≥n, f i=0)
    (hP : P=pack (2^w) n f) (hcheck : checkMode w n P k=true) :
    HasMode (fun i=>(f i:ℤ)) k ∧ FirstMode (fun i=>(f i:ℤ)) k ∧ 0<f k := by
  let B : ℕ := 2^w
  let G : ℕ := 2^(w-1)
  change P=pack B n f at hP
  have hG : B=2*G := by
    dsimp [B,G]
    calc
      2^w = 2^(w-1+1) := congrArg (fun j : ℕ=>2^j) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have hGp : 0<G := by positivity
  have hBp : 0<B := by omega
  have hb : ∀ i<n, f i<B := fun i _=>by have hh:=hf i; omega
  have hh : k<n ∧
      ((guardMask B G n + P/B - P) &&& guardMask B G k)=guardMask B G k ∧
      ((guardMask B G n + P - P/B) &&& (B^k * guardMask B G (n-k))) =
        (B^k * guardMask B G (n-k)) ∧
      (0<P/B^k%B ∧ (k=0 ∨ P/B^(k-1)%B < P/B^k%B)) := by
    simpa [checkMode,B,G,Bool.and_eq_true_iff, and_assoc] using hcheck
  obtain ⟨hk,hpre,hpost,hpositive,henter⟩ := hh
  have hn : n≠0 := by omega
  have ht : P/B=pack B n (fun i=>f (i+1)) := by
    rw [hP,show n=n-1+1 by omega,pack_div B (n-1) f hBp (hb 0 (by omega))]
    symm
    rw [pack_zero_last B (n-1) (fun i=>f (i+1)) (hz _ (by omega))]
  have hpos : guardMask B G n+P/B-P=pack B n (fun i=>G+f (i+1)-f i) := by
    rw [ht,hP,guardMask,← pack_add]
    have he := pack_add_cancel B n (fun i=>G+f (i+1))
      (fun i=>G+f (i+1)-f i) f (fun i _=>by dsimp only; have hh:=hf i; change f i<G at hh; omega)
    omega
  have hneg : guardMask B G n+P-P/B=pack B n (fun i=>G+f i-f (i+1)) := by
    rw [ht,hP,guardMask,← pack_add]
    have he := pack_add_cancel B n (fun i=>G+f i)
      (fun i=>G+f i-f (i+1)) (fun i=>f (i+1)) (fun i _=>by dsimp only; have hh:=hf (i+1); change f (i+1)<G at hh; omega)
    omega
  have hm : HasMode (fun i=>(f i:ℤ)) k := by
    constructor
    · intro i hi
      have hv := land_covers _ _ _ hpre (guardMask_bit w k i hw hi)
      rw [hpos] at hv
      have hf' : ∀ j<n, G+f (j+1)-f j<B := fun j _=>by have hh:=hf (j+1); change f (j+1)<G at hh; omega
      have hv' := pack_guard_bit w n i (fun j=>G+f (j+1)-f j) hw hf' (by omega)
      change (pack B n (fun j=>G+f (j+1)-f j)).testBit _ =
        decide (G≤G+f (i+1)-f i) at hv'
      rw [hv] at hv'
      have hh := of_decide_eq_true hv'.symm
      have hg := hf i
      change f i<G at hg
      change (f i:ℤ)≤(f (i+1):ℤ)
      exact_mod_cast (show f i≤f (i+1) by omega)
    · intro i hi
      by_cases hn' : i<n
      · have hv := land_covers _ _ _ hpost (shiftedGuard_bit w (n-k) k i hw hi (by omega))
        rw [hneg] at hv
        have hf' : ∀ j<n, G+f j-f (j+1)<B := fun j _=>by have hh:=hf j; change f j<G at hh; omega
        have hv' := pack_guard_bit w n i (fun j=>G+f j-f (j+1)) hw hf' hn'
        change (pack B n (fun j=>G+f j-f (j+1))).testBit _ =
          decide (G≤G+f i-f (i+1)) at hv'
        rw [hv] at hv'
        have hh := of_decide_eq_true hv'.symm
        have hg := hf (i+1)
        change f (i+1)<G at hg
        change (f (i+1):ℤ)≤(f i:ℤ)
        exact_mod_cast (show f (i+1)≤f i by omega)
      · simp [hz i (by omega),hz (i+1) (by omega)]
  have hval : ∀ j<n, P/B^j%B=f j := fun j hj=>by
    rw [hP]
    exact pack_digit B n j f hBp hb hj
  rw [hval k hk] at hpositive henter
  refine ⟨hm,Exact.firstMode_of_entrance hm ?_,hpositive⟩
  rcases henter with h0|he
  · exact Or.inl h0
  · rw [hval (k-1) (by omega)] at he
    exact Or.inr (by exact_mod_cast he)

end ShortSpider.Packed
