import ShortSpider.PackedFast
import ShortSpider.CheckerComplete
import ShortSpider.LinearRecurrence

namespace ShortSpider.Packed
open Polynomial

structure Modes where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
deriving Repr

def correctionCheck (b c : ℕ) (m : Modes) : Bool :=
  spiderModeCheckFast 0 b c m.p &&
  spiderModeCheckFast 1 b c m.q &&
  spiderModeCheckFast 0 (b+1) c m.r &&
  decide (m.p≤m.q ∧ m.q≤m.p+1 ∧ m.q≤m.r ∧ m.r≤m.q+1) &&
  (if b>0 then spiderModeCheckFast 0 (b-1) (c+1) m.s &&
    decide (m.p≤m.s ∧ m.s≤m.p+1) else true)

theorem packedPairFast (a b c A B C p q : ℕ)
    (hp : spiderModeCheckFast a b c p=true) (hq : spiderModeCheckFast A B C q=true)
    (hstep : p≤q ∧ q≤p+1) :
    Exact.correctedPairFast (Exact.spiderCoeffs a b c) (Exact.spiderCoeffs A B C)=true := by
  rw [spiderModeCheckFast_eq] at hp hq
  obtain ⟨hpm,hpf,hpp⟩ := spiderModeCheck_sound a b c p hp
  obtain ⟨hqm,hqf,hqp⟩ := spiderModeCheck_sound A B C q hq
  have he : Exact.get (Exact.spiderCoeffs a b c)=(omissionPoly a b c).coeff :=
    funext (Exact.represents_spider a b c)
  have he' : Exact.get (Exact.spiderCoeffs A B C)=(omissionPoly A B C).coeff :=
    funext (Exact.represents_spider A B C)
  apply Exact.correctedPairFast_complete _ _ p q
  · rwa [he]
  · rwa [he']
  · rwa [he]
  · rwa [he']
  · rwa [he]
  · rwa [he']
  · exact hstep

theorem correctionCheck_sound (b c : ℕ) (m : Modes) (h : correctionCheck b c m=true) :
    Exact.linearCorrectionCase b c=true := by
  unfold correctionCheck at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hq⟩,hr⟩,hstep⟩,hs⟩ := h
  rw [Exact.linearCorrectionCase_eq]
  unfold Exact.correctionCaseFast
  have h1 := packedPairFast 0 b c 1 b c m.p m.q hp hq ⟨hstep.1,hstep.2.1⟩
  have h2 := packedPairFast 1 b c 0 (b+1) c m.q m.r hq hr hstep.2.2
  rw [h1,h2]
  by_cases hb : 0 < b
  · simp only [hb,if_true,Bool.and_eq_true_iff,decide_eq_true_eq] at hs
    have h3 := packedPairFast 0 b c 0 (b-1) (c+1) m.p m.s hp hs.1 hs.2
    simp [hb,h3]
  · simp [hb]

def correctionsCheck (c : ℕ) : ℕ→List Modes→Bool
  | _,[] => true
  | b,m::ms => correctionCheck b c m && correctionsCheck c (b+1) ms

theorem correctionsCheck_sound (c b : ℕ) (ms : List Modes) (h : correctionsCheck c b ms=true) :
    ∀ i < ms.length, Exact.linearCorrectionCase (b+i) c=true := by
  induction ms generalizing b with
  | nil => simp
  | cons m ms ih =>
    have hh := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using correctionCheck_sound b c m hh.1
    | succ i =>
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (b+1) hh.2 i (by simpa using hi)

theorem correctionRow_sound (c : ℕ) (ms : List Modes) (hlen : ms.length=c+5)
    (h : correctionsCheck c 0 ms=true) :
    (List.range (c+5)).all (fun b=>Exact.linearCorrectionCase b c)=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
  simpa using correctionsCheck_sound c 0 ms h b (by omega)

end ShortSpider.Packed
