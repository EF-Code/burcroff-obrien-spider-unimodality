import Mathlib.Tactic

namespace ShortSpider.Packed

/-- Big-integer digit packing, least significant first. -/
def pack (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1,f => f 0+B*pack B n (fun i=>f (i+1))

theorem pack_congr (B n : ℕ) (f g : ℕ→ℕ) (h : ∀ i<n, f i=g i) :
    pack B n f=pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega),ih _ _ (fun i hi=>h (i+1) (by omega))]

theorem pack_add (B n : ℕ) (f g : ℕ→ℕ) :
    pack B n (fun i=>f i+g i)=pack B n f+pack B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack,ih]; ring

theorem pack_add_cancel (B n : ℕ) (f g h : ℕ→ℕ)
    (he : ∀ i<n, f i=g i+h i) :
    pack B n f=pack B n g+pack B n h := by
  rw [pack_congr B n f (fun i=>g i+h i) he,pack_add]

theorem pack_zero_last (B n : ℕ) (f : ℕ→ℕ) (h : f n=0) :
    pack B (n+1) f=pack B n f := by
  induction n generalizing f with
  | zero => simp [pack,h]
  | succ n ih =>
    change f 0+B*pack B (n+1) (fun i=>f (i+1))=f 0+B*pack B n (fun i=>f (i+1))
    rw [ih (fun i=>f (i+1)) (by simpa using h)]

theorem pack_div (B n : ℕ) (f : ℕ→ℕ) (hb : 0<B) (hf : f 0<B) :
    pack B (n+1) f /B=pack B n (fun i=>f (i+1)) := by
  simp only [pack,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hf,zero_add]

theorem pack_digit (B n k : ℕ) (f : ℕ→ℕ) (hb : 0<B)
    (hf : ∀ i<n, f i<B) (hk : k<n) :
    pack B n f / B^k % B=f k := by
  induction k generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [pow_zero,Nat.div_one,pack,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ, mul_comm (B^k) B,← Nat.div_div_eq_div_mul,
        pack_div B n f hb (hf 0 (by omega))]
      exact ih n (fun i=>f (i+1)) (fun i hi=>hf (i+1) (by omega)) (by omega)

theorem pack_guard_bit (w n k : ℕ) (f : ℕ→ℕ) (hw : 0<w)
    (hf : ∀ i<n, f i<2^w) (hk : k<n) :
    (pack (2^w) n f).testBit (w*k+(w-1))=decide (2^(w-1)≤f k) := by
  have hd := pack_digit (2^w) n k f (by positivity) hf hk
  rw [← pow_mul] at hd
  have he := congrArg (fun x : ℕ => x.testBit (w-1)) hd
  dsimp only at he
  rw [Nat.testBit_mod_two_pow] at he
  simp only [show w-1<w by omega,decide_true,true_and,Nat.testBit_div_two_pow] at he
  rw [Nat.add_comm (w-1) (w*k)] at he
  change (pack (2^w) n f).testBit (w*k+(w-1)) = _ at he
  rw [he,Nat.testBit_to_div_mod]
  rw [decide_eq_decide]
  have hpow : 2^w=2*2^(w-1) := by
    calc
      2^w = 2^(w-1+1) := congrArg (fun j : ℕ=>2^j) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have hlt := hf k hk
  rw [hpow] at hlt
  have hp : 0<2^(w-1) := by positivity
  have hq : f k /2^(w-1)<2 := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hlt)
  rw [Nat.mod_eq_of_lt hq]
  constructor
  · intro h
    simpa using (Nat.le_div_iff_mul_le hp).mp (by omega : 1≤f k /2^(w-1))
  · intro h
    have hh : 1≤f k /2^(w-1) := (Nat.le_div_iff_mul_le hp).2 (by simpa using h)
    omega

def guardMask (B G : ℕ) (n : ℕ) : ℕ := pack B n (fun _=>G)

theorem guardMask_bit (w n k : ℕ) (hw : 0<w) (hk : k<n) :
    (guardMask (2^w) (2^(w-1)) n).testBit (w*k+(w-1))=true := by
  unfold guardMask
  rw [pack_guard_bit w n k _ hw (fun _ _=>by exact pow_lt_pow_right₀ (by norm_num) (by omega)) hk]
  simp

theorem shiftedGuard_bit (w n k i : ℕ) (hw : 0<w) (hi : k ≤ i) (hn : i < k+n) :
    ((2^w)^k * guardMask (2^w) (2^(w-1)) n).testBit (w*i+(w-1))=true := by
  have he : (2^w)^k=2^(w*k) := by rw [pow_mul]
  rw [he,mul_comm,Nat.testBit_mul_two_pow]
  have hmul : w*k≤w*i := Nat.mul_le_mul_left w hi
  have hidx : w*k≤w*i+(w-1) := by omega
  simp only [hidx,decide_true,true_and]
  have he' : w*i+(w-1)-w*k=w*(i-k)+(w-1) := by
    rw [Nat.mul_sub]
    omega
  rw [he']
  exact guardMask_bit w n (i-k) hw (by omega)

theorem land_covers (x mask bit : ℕ) (h : x &&& mask=mask)
    (hb : mask.testBit bit=true) : x.testBit bit=true := by
  have he := congrArg (fun z=>z.testBit bit) h
  simpa [hb] using he

end ShortSpider.Packed
