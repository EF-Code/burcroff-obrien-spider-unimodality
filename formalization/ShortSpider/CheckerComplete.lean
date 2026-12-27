import ShortSpider.HalfMask

namespace ShortSpider.Exact

theorem modeScan_complete (p : List ℤ) (m : ℕ) (h : HasMode (get p) m) :
    modeScan p m=true := by
  induction p generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      by_cases hm : m=0
      · have hh := h.2 0 (by omega)
        simpa [modeScan,hm] using hh
      · have hh := h.1 0 (by omega)
        simpa [modeScan,hm] using hh
    | cons y ys =>
      have ht : HasMode (get (y::ys)) (m-1) := by
        constructor
        · intro i hi
          have hh := h.1 (i+1) (by omega)
          simpa only [get_cons_succ] using hh
        · intro i hi
          have hh := h.2 (i+1) (by omega)
          simpa only [get_cons_succ] using hh
      have hh := ih (m-1) ht
      by_cases hm : m=0
      · have h₀ := h.2 0 (by omega)
        simp only [hm,Nat.zero_sub] at hh
        simpa [modeScan,hm,hh] using h₀
      · have h₀ := h.1 0 (by omega)
        simpa [modeScan,hm,hh] using h₀

def candUpdate (state : ℕ×ℕ×ℤ) (x : ℤ) : ℕ×ℕ×ℤ :=
  if state.2.2 < x then (state.1+1,state.1,x) else (state.1+1,state.2.1,state.2.2)

theorem candFold_index (p : List ℤ) (s : ℕ×ℕ×ℤ) :
    (p.foldl candUpdate s).1=s.1+p.length := by
  induction p generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    unfold candUpdate
    split <;> simp <;> omega

theorem candFold_lt (p : List ℤ) (s : ℕ×ℕ×ℤ) (M : ℤ)
    (hs : s.2.2 < M) (hp : ∀ x∈p, x < M) :
    (p.foldl candUpdate s).2.2 < M := by
  induction p generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · unfold candUpdate
      split
      · exact hp x (by simp)
      · exact hs
    · intro y hy
      exact hp y (by simp [hy])

theorem candFold_stable (p : List ℤ) (s : ℕ×ℕ×ℤ) (hp : ∀ x∈p, x ≤ s.2.2) :
    (p.foldl candUpdate s).2=s.2 := by
  induction p generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hs : ¬s.2.2 < x := not_lt_of_ge (hp x (by simp))
    have he : (candUpdate s x).2=s.2 := by simp [candUpdate,hs]
    rw [ih,he]
    intro y hy
    rw [he]
    exact hp y (by simp [hy])

theorem get_eq_getElem (p : List ℤ) (i : ℕ) (hi : i < p.length) : get p i=p[i] := by
  simp [get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem candidateFast_of_firstMode (p : List ℤ) (m : ℕ) (hm : FirstMode (get p) m)
    (hpos : 0 < get p m) : candidateFast p=m := by
  have hlen : m < p.length := by
    by_contra hn
    rw [at_zero_of_ge (by omega : p.length ≤ m)] at hpos
    omega
  let s := (p.take m).foldl candUpdate (0,0,0)
  have hs1 : s.1=m := by
    unfold s
    rw [candFold_index,List.length_take,min_eq_left (by omega : m ≤ p.length)]
    simp
  have hs2 : s.2.2 < get p m := by
    apply candFold_lt _ _ _ hpos
    intro x hx
    obtain ⟨i,hi,hx'⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at hx'
    rw [← hx',← get_eq_getElem]
    · have hi' : i < m := by rw [List.length_take] at hi; omega
      exact hm.2 i hi'
  have htail : ∀ x∈p.drop (m+1), x ≤ get p m := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop] at hx'
    rw [← hx',← get_eq_getElem]
    exact hm.1 _
  have hstep : candUpdate s (get p m)=(m+1,m,get p m) := by
    simp [candUpdate,hs1,hs2]
  have he : p=p.take m++get p m::p.drop (m+1) := by
    conv_lhs => rw [← List.take_append_drop m p]
    rw [List.drop_eq_getElem_cons hlen,get_eq_getElem p m hlen]
  unfold candidateFast
  change (p.foldl candUpdate (0,0,0)).2.1=m
  conv_lhs => rw [he,List.foldl_append,List.foldl_cons]
  change ((p.drop (m+1)).foldl candUpdate (candUpdate s (get p m))).2.1=m
  rw [hstep]
  have hh := candFold_stable (p.drop (m+1)) (m+1,m,get p m) htail
  rw [hh]

theorem firstModeFast_complete (p : List ℤ) (m : ℕ)
    (h : HasMode (get p) m) (hf : FirstMode (get p) m) (hp : 0 < get p m) :
    firstModeFast p m=true := by
  unfold firstModeFast
  rw [modeScan_complete p m h]
  simp only [Bool.true_and,decide_eq_true_eq]
  refine ⟨hp,?_⟩
  by_cases hm : m=0
  · exact Or.inl hm
  · exact Or.inr (hf.2 (m-1) (by omega))

theorem correctedPairFast_complete (p q : List ℤ) (i j : ℕ)
    (hp : HasMode (get p) i) (hq : HasMode (get q) j)
    (hfp : FirstMode (get p) i) (hfq : FirstMode (get q) j)
    (hposp : 0 < get p i) (hposq : 0 < get q j) (hstep : i ≤ j ∧ j ≤ i+1) :
    correctedPairFast p q=true := by
  unfold correctedPairFast
  rw [candidateFast_of_firstMode p i hfp hposp,candidateFast_of_firstMode q j hfq hposq]
  dsimp only
  rw [firstModeFast_complete p i hp hfp hposp,firstModeFast_complete q j hq hfq hposq]
  simp [hstep.1,hstep.2]

end ShortSpider.Exact
