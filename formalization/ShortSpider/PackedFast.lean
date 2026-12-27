import ShortSpider.PackedSpider

namespace ShortSpider.Packed

theorem pack_geometric (B n : ℕ) (hB : 1<B) :
    (B-1)*pack B n (fun _=>1)=B^n-1 := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,pow_succ]
    calc
      _ = B*((B-1)*pack B n (fun _=>1))+(B-1) := by ring
      _ = B*(B^n-1)+(B-1) := by rw [ih]
      _ = B^n*B-1 := by
        rw [Nat.mul_sub_left_distrib,mul_one,mul_comm B (B^n)]
        have h : 1≤B^n := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hh := Nat.le_mul_of_pos_left B (by omega : 0<B^n)
        omega

theorem pack_const_mul (B G n : ℕ) :
    pack B n (fun _=>G)=pack B n (fun _=>1)*G := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih]; ring

def fastGuardMask (B G n : ℕ) : ℕ := ((B^n-1)/(B-1))*G

theorem fastGuardMask_eq (B G n : ℕ) (hB : 1<B) :
    fastGuardMask B G n=guardMask B G n := by
  unfold fastGuardMask guardMask
  rw [pack_const_mul,← pack_geometric B n hB,Nat.mul_div_cancel_left _ (by omega : 0<B-1)]

def checkModeFast (w n P k : ℕ) : Bool :=
  let B := 2^w
  let G := 2^(w-1)
  let T := P/B
  let mask := fastGuardMask B G n
  let pos := mask+T-P
  let neg := mask+P-T
  let pre := fastGuardMask B G k
  let post := B^k * fastGuardMask B G (n-k)
  decide (k<n) && (pos &&& pre == pre) && (neg &&& post == post) &&
    decide (0 < P/B^k % B ∧ (k=0 ∨ P/B^(k-1)%B < P/B^k%B))

theorem checkModeFast_eq (w n P k : ℕ) (hw : 0<w) :
    checkModeFast w n P k=checkMode w n P k := by
  have hB : 1<(2:ℕ)^w := one_lt_pow₀ (by norm_num) (by omega)
  simp only [checkModeFast,checkMode,fastGuardMask_eq _ _ _ hB]

def spiderModeCheckFast (a b c k : ℕ) : Bool :=
  let m := a+b+2*c
  let w := 2*m+3
  checkModeFast w (m+2) (packedSpider a b c (2^w)) k

theorem spiderModeCheckFast_eq (a b c k : ℕ) :
    spiderModeCheckFast a b c k=spiderModeCheck a b c k := by
  unfold spiderModeCheckFast spiderModeCheck
  exact checkModeFast_eq _ _ _ _ (by omega)

end ShortSpider.Packed
